import Heis.Basic

/-!
# Finite windows and block counting

A continuous shift-commuting homomorphism between subgroups of `ℤ → G`, `ℤ → K` (`K` discrete)
is a sliding block code: there is a radius `r` such that output coordinates `0, …, n-1` depend only
on input coordinates `-r, …, n-1+r`.  The proof uses only that the kernel of `x ↦ φ(x)₀` is open
(no compactness, no Curtis–Hedlund–Lyndon).  Then a counting lemma and a growth lemma.
-/

open Filter Topology

namespace HeisShift

lemma iterate_shift_apply {α : Type*} (k : ℕ) (x : ℤ → α) (i : ℤ) :
    (shift^[k] x) i = x (i + k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [shift]
    congr 1; push_cast; ring

section Window

variable {G K : Type*} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
  [DiscreteTopology K] {X : Subgroup (ℤ → G)} {Y : Subgroup (ℤ → K)}

omit [TopologicalSpace G] in
lemma iterate_mem (hX : ∀ x ∈ X, shift x ∈ X) (k : ℕ) {x : ℤ → G} (hx : x ∈ X) :
    shift^[k] x ∈ X := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact hX _ ih

omit [TopologicalSpace G] [TopologicalSpace K] [DiscreteTopology K] in
lemma iterate_comm (φ : X →* Y) (hX : ∀ x ∈ X, shift x ∈ X)
    (hc : ∀ (x : X) (hx : shift (x : ℤ → G) ∈ X),
      ((φ ⟨shift x, hx⟩ : Y) : ℤ → K) = shift (φ x : ℤ → K))
    (k : ℕ) (x : X) :
    ((φ ⟨shift^[k] x.1, iterate_mem hX k x.2⟩ : Y) : ℤ → K) = shift^[k] (φ x).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [← ih]
    exact hc ⟨shift^[k] x.1, iterate_mem hX k x.2⟩ _

lemma exists_radius (φ : X →* Y) (hφ : Continuous φ) :
    ∃ r : ℕ, ∀ z : X, (∀ i : ℤ, -(r : ℤ) ≤ i → i ≤ r → z.1 i = 1) → (φ z).1 0 = 1 := by
  have hU : IsOpen {z : X | (φ z).1 0 = 1} :=
    (isOpen_discrete {(1 : K)}).preimage
      ((continuous_apply 0).comp (continuous_subtypeVal.comp hφ))
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 hU
  have h1 : (1 : ℤ → G) ∈ V := by
    have : (1 : X) ∈ Subtype.val ⁻¹' V := by rw [hVU]; simp
    simpa using this
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 hV 1 h1
  refine ⟨I.sup (fun i => i.natAbs), fun z hz => ?_⟩
  have hzV : z.1 ∈ V := hIu (by
    intro i hi
    have hle : i.natAbs ≤ I.sup (fun i => i.natAbs) :=
      Finset.le_sup (f := fun i : ℤ => i.natAbs) hi
    rw [hz i (by omega) (by omega)]
    exact (hu i hi).2)
  have : z ∈ Subtype.val ⁻¹' V := hzV
  rw [hVU] at this
  exact this

/-- **Finite window.** -/
theorem window (φ : X →* Y) (hφ : IsAlgFactorMap φ) (hX : ∀ x ∈ X, shift x ∈ X) :
    ∃ r : ℕ, ∀ (n : ℕ) (x y : X), (∀ i : ℤ, -(r : ℤ) ≤ i → i < n + r → x.1 i = y.1 i) →
      ∀ k : ℕ, k < n → (φ x).1 k = (φ y).1 k := by
  obtain ⟨r, hr⟩ := exists_radius φ hφ.1
  refine ⟨r, fun n x y hxy k hk => ?_⟩
  have key := hr ⟨shift^[k] (x⁻¹ * y).1, iterate_mem hX k (x⁻¹ * y).2⟩ (fun i h1 h2 => by
    simp only [iterate_shift_apply]
    show (x.1 (i + k))⁻¹ * y.1 (i + k) = 1
    rw [hxy (i + k) (by omega) (by omega)]; simp)
  rw [iterate_comm φ hX hφ.2.2 k (x⁻¹ * y), iterate_shift_apply, zero_add, map_mul, map_inv] at key
  have : ((φ x).1 k)⁻¹ * (φ y).1 k = 1 := key
  exact inv_mul_eq_one.1 this

end Window

/-- **Counting.**  If `F` is onto `ℤ → β` and `F x`, `F y` agree on `[0, n)` whenever
`κ x = κ y`, then `|β|^n ≤ |α|`. -/
lemma card_pow_le {α β Ω : Type*} [Finite α] [Nonempty β] (F : Ω → ℤ → β)
    (hF : Function.Surjective F) (κ : Ω → α) (n : ℕ)
    (h : ∀ x y, κ x = κ y → ∀ k : ℕ, k < n → F x k = F y k) :
    Nat.card β ^ n ≤ Nat.card α := by
  classical
  let ext : (Fin n → β) → ℤ → β := fun t i =>
    if hi : 0 ≤ i ∧ i < n then t ⟨i.toNat, by omega⟩ else Classical.arbitrary β
  have hinj : Function.Injective (fun t => κ (Function.surjInv hF (ext t))) := by
    intro t t' htt
    funext j
    have := h _ _ htt j j.2
    rw [Function.surjInv_eq hF, Function.surjInv_eq hF] at this
    simpa [ext] using this
  have := Nat.card_le_card_of_injective _ hinj
  simpa [Nat.card_fun] using this

/-- **Growth.**  `aⁿ ≤ bⁿ C` for all `n` (with `b > 0`) forces `a ≤ b`. -/
lemma le_of_pow_le {a b C : ℕ} (hb : 0 < b) (h : ∀ n : ℕ, a ^ n ≤ b ^ n * C) : a ≤ b := by
  by_contra hab'
  have hab := not_le.1 hab'
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : (1 : ℝ) < a / b := by
    rw [one_lt_div hb0]; exact_mod_cast hab
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h1).eventually_gt_atTop (C : ℝ)).exists
  have hb' : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  rw [div_pow, lt_div_iff₀ hb'] at hn
  have : ((a : ℝ)) ^ n ≤ (b : ℝ) ^ n * C := by exact_mod_cast h n
  nlinarith

end HeisShift
