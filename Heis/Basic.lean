import Heis.Statement

/-!
# Claims 1–4: `X_p` is a nonabelian group shift, a full `p²`-shift in `(a,c)`-coordinates,
its closed commutator subgroup is the centre-valued sequences, and homoclinic points are dense.
-/

open Filter Topology
open scoped commutatorElement

namespace HeisShift

variable {p : ℕ}

/-! ## Helpers -/

/-- Lift an `a`-sequence (and a `c`-sequence) to a point of `X_p`. -/
def ofAC (a c : ℤ → ZMod p) : ℤ → Heis p := fun n => ⟨a n, a (n + 1), c n⟩

lemma ofAC_mem (a c : ℤ → ZMod p) : ofAC a c ∈ Xp p := fun _ => rfl

lemma mem_Xp {x : ℤ → Heis p} : x ∈ Xp p ↔ ∀ n, (x n).b = (x (n + 1)).a := Iff.rfl

/-- A point of `X_p` is determined by its `a`- and `c`-coordinates. -/
lemma eq_ofAC {x : ℤ → Heis p} (hx : x ∈ Xp p) :
    x = ofAC (fun n => (x n).a) (fun n => (x n).c) := by
  funext n; ext <;> simp [ofAC, hx n]

/-- Coordinatewise eventual equality of a sequence of points in `S` puts the limit in `closure S`
(discrete alphabet). -/
lemma mem_closure_of_eventually_eq {G : Type*} [TopologicalSpace G] [DiscreteTopology G]
    (S : Set (ℤ → G)) (x : ℤ → G) (s : ℕ → ℤ → G) (hS : ∀ N, s N ∈ S)
    (h : ∀ n, ∀ᶠ N in atTop, s N n = x n) : x ∈ closure S := by
  have ht : Tendsto s atTop (𝓝 x) := tendsto_pi_nhds.2 fun n => by
    rw [nhds_discrete]; exact tendsto_pure.2 (h n)
  exact mem_closure_of_tendsto ht (Eventually.of_forall hS)

lemma eventually_lt_cast (n : ℤ) : ∀ᶠ N : ℕ in atTop, n < (N : ℤ) := by
  refine (eventually_ge_atTop (n.toNat + 1)).mono fun N hN => ?_
  have := Int.self_le_toNat n
  omega

lemma eventually_neg_lt_cast (n : ℤ) : ∀ᶠ N : ℕ in atTop, -(N : ℤ) ≤ n := by
  refine (eventually_ge_atTop ((-n).toNat)).mono fun N hN => ?_
  have := Int.self_le_toNat (-n)
  omega

/-! ## Claim 1 -/

lemma isClosed_Xp : IsClosed (Xp p : Set (ℤ → Heis p)) := by
  have : (Xp p : Set (ℤ → Heis p)) = ⋂ n : ℤ, {x | (x n).b = (x (n + 1)).a} := by
    ext x; simp [mem_Xp]
  rw [this]
  refine isClosed_iInter fun n => isClosed_eq ?_ ?_
  · exact (continuous_of_discreteTopology (f := Heis.b)).comp (continuous_apply n)
  · exact (continuous_of_discreteTopology (f := Heis.a)).comp (continuous_apply (n + 1))

lemma mem_Xp_iff_shift (x : ℤ → Heis p) : x ∈ Xp p ↔ shift x ∈ Xp p := by
  constructor
  · intro hx n; exact hx (n + 1)
  · intro hx n
    have := hx (n - 1)
    simp only [shift, sub_add_cancel] at this
    exact this

theorem claim_groupShift (hp : p.Prime) : Claim_groupShift p := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨⟨isClosed_Xp, mem_Xp_iff_shift⟩, ?_⟩
  refine ⟨ofAC (Pi.single 0 1) 0, ofAC_mem _ _, ofAC (Pi.single 1 1) 0, ofAC_mem _ _, ?_⟩
  intro h
  have := congrArg (fun x => (x 0).c) h
  simp [ofAC] at this

/-! ## Claim 2 -/

/-- The inverse of `acCoord`. -/
def acInv (y : ℤ → ZMod p × ZMod p) : Xp p := ⟨ofAC (fun n => (y n).1) (fun n => (y n).2), ofAC_mem _ _⟩

theorem claim_fullShift : Claim_fullShift p := by
  let e : Xp p ≃ (ℤ → ZMod p × ZMod p) :=
    { toFun := acCoord
      invFun := acInv
      left_inv := fun x => Subtype.ext (eq_ofAC x.2).symm
      right_inv := fun y => by funext n; rfl }
  have hc : Continuous e := by
    refine continuous_pi fun n => ?_
    show Continuous fun x : Xp p => acCoord x n
    have : (fun x : Xp p => acCoord x n) =
        (fun q : Heis p => (q.a, q.c)) ∘ (fun x : ℤ → Heis p => x n) ∘ Subtype.val := rfl
    rw [this]
    exact continuous_of_discreteTopology.comp ((continuous_apply n).comp continuous_subtypeVal)
  have hi : Continuous e.symm := by
    refine Continuous.subtype_mk (continuous_pi fun n => ?_) _
    have : (fun y : ℤ → ZMod p × ZMod p => ofAC (fun n => (y n).1) (fun n => (y n).2) n) =
        (fun q : (ZMod p × ZMod p) × (ZMod p × ZMod p) => (⟨q.1.1, q.2.1, q.1.2⟩ : Heis p)) ∘
          (fun y => (y n, y (n + 1))) := rfl
    rw [this]
    exact continuous_of_discreteTopology.comp
      ((continuous_apply n).prodMk (continuous_apply (n + 1)))
  exact ⟨⟨e, hc, hi⟩, rfl, fun x hx => rfl⟩

/-! ## Claim 4 -/

/-- Truncation of a sequence to `[-N, N]` (zero outside). -/
def trunc (N : ℕ) (f : ℤ → ZMod p) : ℤ → ZMod p :=
  fun n => if -(N : ℤ) ≤ n ∧ n ≤ N then f n else 0

theorem claim_homoclinicDense : Claim_homoclinicDense p := by
  intro x hx
  let s : ℕ → ℤ → Heis p := fun N =>
    ofAC (trunc N fun n => (x n).a) (trunc N fun n => (x n).c)
  refine mem_closure_of_eventually_eq _ x s (fun N => ⟨ofAC_mem _ _, ?_⟩) fun n => ?_
  · refine (Set.finite_Icc (-(N : ℤ) - 1) N).subset fun n hn => ?_
    simp only [Set.mem_ofPred_eq, s, ofAC, trunc] at hn
    simp only [Set.mem_Icc]
    by_contra h
    apply hn
    ext <;> simp only [Heis.one_a, Heis.one_b, Heis.one_c] <;> split_ifs <;> first | rfl | omega
  · filter_upwards [eventually_lt_cast n, eventually_neg_lt_cast n] with N h1 h2
    have h3 : n ≤ N := h1.le
    have h4 : n + 1 ≤ N := h1
    have h5 : -(N : ℤ) ≤ n + 1 := by omega
    ext <;> simp [s, ofAC, trunc, h2, h3, h4, h5, hx n]

/-! ## Claim 3 -/

/-- The subgroup of centre-valued sequences. -/
def centralSub (p : ℕ) : Subgroup (ℤ → Heis p) where
  carrier := centralSeq p
  mul_mem' := by
    intro x y hx hy n; simp [(hx n).1, (hx n).2, (hy n).1, (hy n).2]
  one_mem' := by intro n; simp
  inv_mem' := by intro x hx n; simp [(hx n).1, (hx n).2]

lemma isClosed_centralSeq : IsClosed (centralSeq p) := by
  have : centralSeq p = ⋂ n : ℤ, ({x | (x n).a = 0} ∩ {x | (x n).b = 0}) := by
    ext x; simp [centralSeq]
  rw [this]
  refine isClosed_iInter fun n => IsClosed.inter (isClosed_eq ?_ continuous_const)
    (isClosed_eq ?_ continuous_const)
  · exact (continuous_of_discreteTopology (f := Heis.a)).comp (continuous_apply n)
  · exact (continuous_of_discreteTopology (f := Heis.b)).comp (continuous_apply n)

@[simp] lemma commutator_a (g h : Heis p) : (⁅g, h⁆).a = 0 := by
  simp [commutatorElement_def]
@[simp] lemma commutator_b (g h : Heis p) : (⁅g, h⁆).b = 0 := by
  simp [commutatorElement_def]
@[simp] lemma commutator_c (g h : Heis p) : (⁅g, h⁆).c = g.a * h.b - h.a * g.b := by
  simp [commutatorElement_def]; ring

lemma commutator_le_central : ⁅Xp p, Xp p⁆ ≤ centralSub p := by
  rw [Subgroup.commutator_le]
  intro g _ h _ n
  exact ⟨commutator_a (g n) (h n), commutator_b (g n) (h n)⟩

/-- Right partial sums `A n = ∑_{n ≤ i < N} c i`, so that `A n - A (n+1) = c n` for `n < N`. -/
def partialSum (c : ℤ → ZMod p) (N : ℤ) : ℤ → ZMod p := fun n => ∑ i ∈ Finset.Ico n N, c i

lemma partialSum_sub (c : ℤ → ZMod p) (N n : ℤ) :
    partialSum c N n - partialSum c N (n + 1) = if n < N then c n else 0 := by
  unfold partialSum
  split_ifs with h
  · rw [Finset.Ico_add_one_left_eq_Ioo, ← Finset.insert_left_Ioo h,
      Finset.sum_insert (by simp)]
    ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]; simp

/-- The commutator of `ofAC (partialSum c N) 0` with the constant point `(1,1,0)` is the central
sequence with `c`-values `c n` for `n < N` and `0` for `n ≥ N`. -/
lemma commutator_partialSum (c : ℤ → ZMod p) (N : ℤ) (n : ℤ) :
    (⁅ofAC (partialSum c N) 0, ofAC (fun _ => 1) 0⁆ : ℤ → Heis p) n =
      ⟨0, 0, if n < N then c n else 0⟩ := by
  rw [← partialSum_sub]
  ext
  · exact commutator_a _ _
  · exact commutator_b _ _
  · change (⁅ofAC (partialSum c N) 0 n, ofAC (fun _ => (1 : ZMod p)) 0 n⁆).c = _
    simp [ofAC]

lemma partialSum_commutator_mem (c : ℤ → ZMod p) (N : ℤ) :
    (⁅ofAC (partialSum c N) 0, ofAC (fun _ => 1) 0⁆ : ℤ → Heis p) ∈ ⁅Xp p, Xp p⁆ :=
  Subgroup.commutator_mem_commutator (ofAC_mem _ _) (ofAC_mem _ _)

theorem claim_commutator : Claim_commutator p := by
  apply le_antisymm
  · exact closure_minimal (fun x hx => commutator_le_central hx) isClosed_centralSeq
  · intro z hz
    refine mem_closure_of_eventually_eq _ z
      (fun N => ⁅ofAC (partialSum (fun n => (z n).c) N) 0, ofAC (fun _ => 1) 0⁆)
      (fun N => partialSum_commutator_mem _ _) fun n => ?_
    filter_upwards [eventually_lt_cast n] with N hN
    rw [commutator_partialSum]; simp only [hN, ite_true]
    ext <;> simp [(hz n).1, (hz n).2]

end HeisShift
