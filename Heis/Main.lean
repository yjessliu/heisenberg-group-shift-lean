import Heis.Window

/-!
# Main theorem: Claims 17.1 and 17.2, and the full package `HeisClaim`
-/

open scoped commutatorElement

namespace HeisShift

variable {p : ℕ}

lemma Xp_shift_mem : ∀ x ∈ Xp p, shift x ∈ Xp p := fun x hx => (mem_Xp_iff_shift x).1 hx

/-- An algebraic factor map onto an abelian Bernoulli shift kills `⁅X_p, X_p⁆`. -/
lemma kills_commutator {H : Type} [Group H] (hH : ∀ a b : H, a * b = b * a)
    (φ : Xp p →* Bernoulli H) (z : ℤ → Heis p) (hz : z ∈ ⁅Xp p, Xp p⁆) (hz' : z ∈ Xp p) :
    φ ⟨z, hz'⟩ = 1 := by
  have hle : ⁅Xp p, Xp p⁆ ≤ (φ.ker).map (Xp p).subtype := by
    rw [Subgroup.commutator_le]
    intro g₁ h₁ g₂ h₂
    refine ⟨⁅(⟨g₁, h₁⟩ : Xp p), ⟨g₂, h₂⟩⁆, ?_, rfl⟩
    change φ ⁅(⟨g₁, h₁⟩ : Xp p), ⟨g₂, h₂⟩⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subtype.ext (funext fun n => hH _ _)
  obtain ⟨w, hw, hwz⟩ := hle hz
  have : w = ⟨z, hz'⟩ := Subtype.ext hwz
  rw [← this]; exact hw

lemma card_fun_zmod (m : ℕ) : Nat.card (Fin m → ZMod p) = p ^ m := by
  simp [Nat.card_fun, Nat.card_zmod]

theorem claim_17_1 (hp : p.Prime) : Claim_17_1 p := by
  have : Fact p.Prime := ⟨hp⟩
  intro H _ _ _ _ hcard ⟨φ, hφ⟩
  have hH : ∀ a b : H, a * b = b * a :=
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard).is_comm.comm
  obtain ⟨r, hr⟩ := window φ hφ Xp_shift_mem
  -- `φ x` on `[0, n)` depends only on the `a`-coordinates of `x` on `[-r, n + r]`.
  have key : ∀ (n : ℕ) (x y : Xp p),
      (∀ i : ℤ, -(r : ℤ) ≤ i → i < n + r + 1 → (x.1 i).a = (y.1 i).a) →
      ∀ k : ℕ, k < n → (φ x).1 k = (φ y).1 k := by
    intro n x y hxy
    let w : Xp p := x⁻¹ * y
    let c : ℤ → ZMod p := fun i => (w.1 i).c
    let z : ℤ → Heis p := ⁅ofAC (partialSum c (n + r)) 0, ofAC (fun _ => 1) 0⁆
    have hzX : z ∈ Xp p := by
      simp only [z, commutatorElement_def]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (ofAC_mem _ _)
        (ofAC_mem _ _)) (Subgroup.inv_mem _ (ofAC_mem _ _))) (Subgroup.inv_mem _ (ofAC_mem _ _))
    have hφz : φ ⟨z, hzX⟩ = 1 :=
      kills_commutator hH φ z (partialSum_commutator_mem _ _) hzX
    let Z : Xp p := ⟨z, hzX⟩
    have hwa : ∀ i : ℤ, -(r : ℤ) ≤ i → i < n + r + 1 → (w.1 i).a = 0 := by
      intro i h1 h2
      show (x.1 i)⁻¹.a + (y.1 i).a = 0
      rw [Heis.inv_a, hxy i h1 h2]; ring
    have hwZ : ∀ i : ℤ, -(r : ℤ) ≤ i → i < n + r → w.1 i = z i := by
      intro i h1 h2
      simp only [z]
      rw [commutator_partialSum]; simp only [h2, ite_true]
      ext
      · exact hwa i h1 (by omega)
      · show (w.1 i).b = 0
        rw [w.2 i]; exact hwa (i + 1) (by omega) (by omega)
      · rfl
    intro k hk
    have h := hr n x (y * Z⁻¹) (fun i h1 h2 => by
      show x.1 i = y.1 i * (z i)⁻¹
      rw [← hwZ i h1 h2]
      show x.1 i = y.1 i * ((x.1 i)⁻¹ * y.1 i)⁻¹
      group) k hk
    rw [h, map_mul, map_inv, hφz, inv_one, mul_one]
  -- Counting.
  have hcount : ∀ n : ℕ, Nat.card H ^ n ≤ p ^ (n + 2 * r + 1) := by
    intro n
    have := card_pow_le (fun x : Xp p => (φ x).1)
      (fun t => by
        obtain ⟨x, hx⟩ := hφ.2.1 ⟨t, Subgroup.mem_top t⟩
        exact ⟨x, congrArg Subtype.val hx⟩)
      (fun x : Xp p => fun j : Fin (n + 2 * r + 1) => (x.1 (-(r : ℤ) + j)).a) n
      (fun x y hκ => key n x y fun i h1 h2 => by
        have := congrFun hκ ⟨(i + r).toNat, by omega⟩
        have e : -(r : ℤ) + (((i + r).toNat : ℕ) : ℤ) = i := by omega
        simp only at this
        rwa [e] at this)
    rwa [card_fun_zmod] at this
  have h := hcount (2 * r + 2)
  rw [hcard, ← pow_mul] at h
  have := Nat.pow_lt_pow_right hp.one_lt (show 2 * r + 2 + 2 * r + 1 < 2 * (2 * r + 2) by omega)
  omega

theorem claim_17_2 (hp : p.Prime) : Claim_17_2 p := by
  have : Fact p.Prime := ⟨hp⟩
  intro H _ _ _ _ ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩
  have hp2 : Nat.card (ZMod p × ZMod p) = p ^ 2 := by simp [sq]
  -- `|H| ≤ p²` from `φ : X_p → H^ℤ`.
  have hle : Nat.card H ≤ p ^ 2 := by
    obtain ⟨r, hr⟩ := window φ hφ Xp_shift_mem
    refine le_of_pow_le (C := (p ^ 2) ^ (2 * r + 1)) (pow_pos hp.pos 2) fun n => ?_
    have := card_pow_le (fun x : Xp p => (φ x).1)
      (fun t => by
        obtain ⟨x, hx⟩ := hφ.2.1 ⟨t, Subgroup.mem_top t⟩
        exact ⟨x, congrArg Subtype.val hx⟩)
      (fun x : Xp p => fun j : Fin (n + 2 * r + 1) => acCoord x (-(r : ℤ) + j)) n
      (fun x y hκ => hr n x y fun i h1 h2 => by
        have hi : ∀ i : ℤ, -(r : ℤ) ≤ i → i < n + r + 1 → acCoord x i = acCoord y i := by
          intro i h1 h2
          have := congrFun hκ ⟨(i + r).toNat, by omega⟩
          have e : -(r : ℤ) + (((i + r).toNat : ℕ) : ℤ) = i := by omega
          simp only at this
          rwa [e] at this
        have h0 := hi i h1 (by omega)
        have h1' := hi (i + 1) (by omega) (by omega)
        simp only [acCoord, Prod.mk.injEq] at h0 h1'
        ext
        · exact h0.1
        · rw [x.2 i, y.2 i]; exact h1'.1
        · exact h0.2)
    rw [Nat.card_fun, hp2] at this
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    calc Nat.card H ^ n ≤ (p ^ 2) ^ (n + 2 * r + 1) := this
      _ = (p ^ 2) ^ n * (p ^ 2) ^ (2 * r + 1) := by rw [← pow_add]; ring_nf
  -- `p² ≤ |H|` from `ψ : H^ℤ → X_p`.
  have hge : p ^ 2 ≤ Nat.card H := by
    obtain ⟨r, hr⟩ := window ψ hψ (fun x _ => Subgroup.mem_top _)
    refine le_of_pow_le (C := Nat.card H ^ (2 * r)) Nat.card_pos fun n => ?_
    have := card_pow_le (fun y : Bernoulli H => acCoord (ψ y))
      (fun t => by
        obtain ⟨y, hy⟩ := hψ.2.1 (acInv t)
        exact ⟨y, by show acCoord (ψ y) = t; rw [hy]; rfl⟩)
      (fun y : Bernoulli H => fun j : Fin (n + 2 * r) => y.1 (-(r : ℤ) + j)) n
      (fun x y hκ k hk => by
        have := hr n x y (fun i h1 h2 => by
          have := congrFun hκ ⟨(i + r).toNat, by omega⟩
          have e : -(r : ℤ) + (((i + r).toNat : ℕ) : ℤ) = i := by omega
          simp only at this
          rwa [e] at this) k hk
        simp only [acCoord, this])
    rw [hp2, Nat.card_fun] at this
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    calc (p ^ 2) ^ n ≤ Nat.card H ^ (n + 2 * r) := this
      _ = Nat.card H ^ n * Nat.card H ^ (2 * r) := pow_add _ _ _
  exact claim_17_1 hp H (le_antisymm hle hge) ⟨φ, hφ⟩

/-- **Main theorem.** -/
theorem heisClaim : HeisClaim := fun _ hp =>
  ⟨claim_groupShift hp, claim_fullShift, claim_commutator, claim_homoclinicDense,
    claim_17_1 hp, claim_17_2 hp⟩

end HeisShift
