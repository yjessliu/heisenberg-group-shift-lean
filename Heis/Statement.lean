import Mathlib

/-!
# Statement: Boyle, "Open problems in symbolic dynamics" (2008), Questions 17.1 / 17.2
# (Heisenberg group-shift example, `d = 1`)

Definitions follow Boyle–Schraudner.  `G` finite, `G^ℤ = ℤ → G` with the product topology
(`G` discrete) and the coordinatewise product.

* A **group shift** is a closed, shift-invariant subgroup `X ≤ G^ℤ`.
* A **Bernoulli group shift** is the full group `H^ℤ`, `H` finite (entropy `log |H|`).
* An **algebraic factor map** `X → Y` is a continuous, shift-commuting, surjective group
  homomorphism.  `X`, `Y` are **weakly algebraically equivalent** if each is an algebraic factor
  of the other.

Intended questions.
* 17.1: must a (c.p.e.) nonabelian group shift have an *equal-entropy* algebraic Bernoulli factor?
* 17.2: is every c.p.e. nonabelian group shift weakly algebraically equivalent to a Bernoulli
  group shift?

The example.  `Heis p = (ZMod p)³` with `(a,b,c)(a',b',c') = (a+a', b+b', c+c'+a b')`, and
`X_p = {x ∈ Heis(p)^ℤ : b(x n) = a(x (n+1)) for all n}`.

We state, for every prime `p`:
1. `X_p` is a nonabelian group shift.
2. `x ↦ (n ↦ (a (x n), c (x n)))` is a shift-commuting homeomorphism of `X_p` onto the full
   `p²`-shift `ℤ → ZMod p × ZMod p` (so `h(X_p) = log p²`; entropy itself is not formalized).
3. The closure of the commutator subgroup of `X_p` is the set of centre-valued sequences
   `{x | ∀ n, a (x n) = 0 ∧ b (x n) = 0}`.
4. Finitely supported points are dense in `X_p` (homoclinic points dense; by Boyle–Schraudner
   Prop. 2.5(4), not formalized, this is c.p.e.).
5. (17.1, equal-entropy reading) For every finite group `H` with `|H| = p²` there is NO algebraic
   factor map `X_p → H^ℤ`.
6. (17.2) For NO finite group `H` are `X_p` and `H^ℤ` weakly algebraically equivalent.
   (Entropy-free: no entropy hypothesis appears.)
-/

namespace HeisShift

/-! ## The Heisenberg group over `ZMod p` -/

/-- Elements `(a, b, c)` of the Heisenberg group mod `p`.  A `structure`, so it does NOT
inherit the componentwise (abelian) product. -/
@[ext]
structure Heis (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p

namespace Heis

variable {p : ℕ}

instance : Mul (Heis p) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One (Heis p) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (Heis p) := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

@[simp] lemma mul_a (x y : Heis p) : (x * y).a = x.a + y.a := rfl
@[simp] lemma mul_b (x y : Heis p) : (x * y).b = x.b + y.b := rfl
@[simp] lemma mul_c (x y : Heis p) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] lemma one_a : (1 : Heis p).a = 0 := rfl
@[simp] lemma one_b : (1 : Heis p).b = 0 := rfl
@[simp] lemma one_c : (1 : Heis p).c = 0 := rfl
@[simp] lemma inv_a (x : Heis p) : x⁻¹.a = -x.a := rfl
@[simp] lemma inv_b (x : Heis p) : x⁻¹.b = -x.b := rfl
@[simp] lemma inv_c (x : Heis p) : x⁻¹.c = -x.c + x.a * x.b := rfl

instance : Group (Heis p) :=
  Group.ofLeftAxioms
    (fun x y z => by ext <;> simp <;> ring)
    (fun x => by ext <;> simp)
    (fun x => by ext <;> simp)

/-- `Heis p` carries the discrete topology. -/
instance : TopologicalSpace (Heis p) := ⊥
instance : DiscreteTopology (Heis p) := ⟨rfl⟩

end Heis

/-! ## Shifts, group shifts, algebraic factor maps -/

/-- The left shift `(σ x) n = x (n + 1)` on `ℤ → G`. -/
def shift {G : Type*} (x : ℤ → G) : ℤ → G := fun n => x (n + 1)

/-- A group shift: a closed subgroup of `ℤ → G` with `σ X = X` (i.e. `x ∈ X ↔ σ x ∈ X`). -/
def IsGroupShift {G : Type*} [Group G] [TopologicalSpace G] (X : Subgroup (ℤ → G)) : Prop :=
  IsClosed (X : Set (ℤ → G)) ∧ ∀ x : ℤ → G, x ∈ X ↔ shift x ∈ X

/-- An algebraic factor map `X → Y` between subgroups of `ℤ → G`, `ℤ → H`: a continuous,
surjective group homomorphism `φ : X →* Y` (subspace topologies) commuting with the shift:
whenever `x ∈ X` and `σ x ∈ X`, `φ (σ x) = σ (φ x)`. -/
def IsAlgFactorMap {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {X : Subgroup (ℤ → G)} {Y : Subgroup (ℤ → H)} (φ : X →* Y) : Prop :=
  Continuous φ ∧ Function.Surjective φ ∧
    ∀ (x : X) (hx : shift (x : ℤ → G) ∈ X), ((φ ⟨shift x, hx⟩ : Y) : ℤ → H) = shift (φ x : ℤ → H)

/-- `Y` is an algebraic factor of `X`. -/
def IsAlgFactor {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    (X : Subgroup (ℤ → G)) (Y : Subgroup (ℤ → H)) : Prop :=
  ∃ φ : X →* Y, IsAlgFactorMap φ

/-- Weak algebraic equivalence: each is an algebraic factor of the other. -/
def WeaklyAlgEquiv {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    (X : Subgroup (ℤ → G)) (Y : Subgroup (ℤ → H)) : Prop :=
  IsAlgFactor X Y ∧ IsAlgFactor Y X

/-- The Bernoulli group shift `H^ℤ` (the whole group `ℤ → H`). -/
abbrev Bernoulli (H : Type*) [Group H] : Subgroup (ℤ → H) := ⊤

/-! ## The example `X_p` -/

/-- `X_p = {x : ℤ → Heis p | ∀ n, b (x n) = a (x (n+1))}`. -/
def Xp (p : ℕ) : Subgroup (ℤ → Heis p) where
  carrier := {x | ∀ n : ℤ, (x n).b = (x (n + 1)).a}
  mul_mem' := by
    intro x y hx hy n
    simp only [Pi.mul_apply, Heis.mul_a, Heis.mul_b]
    rw [hx n, hy n]
  one_mem' := by intro n; rfl
  inv_mem' := by
    intro x hx n
    simp only [Pi.inv_apply, Heis.inv_a, Heis.inv_b]
    rw [hx n]

/-- The `(a, c)`-coordinates of a point: the candidate conjugacy to the full `p²`-shift. -/
def acCoord {p : ℕ} (x : Xp p) : ℤ → ZMod p × ZMod p := fun n => ((x.1 n).a, (x.1 n).c)

/-- The centre-valued sequences `{x | ∀ n, a = b = 0}` (these lie in `X_p`). -/
def centralSeq (p : ℕ) : Set (ℤ → Heis p) := {x | ∀ n, (x n).a = 0 ∧ (x n).b = 0}

/-! ## Claims -/

/-- 1. `X_p` is a nonabelian group shift. -/
def Claim_groupShift (p : ℕ) : Prop :=
  IsGroupShift (Xp p) ∧ ∃ x ∈ Xp p, ∃ y ∈ Xp p, x * y ≠ y * x

/-- 2. `acCoord` is a shift-commuting homeomorphism `X_p ≃ₜ (ℤ → ZMod p × ZMod p)`
(full `p²`-shift; `ZMod p × ZMod p` has the discrete topology). -/
def Claim_fullShift (p : ℕ) : Prop :=
  ∃ e : Xp p ≃ₜ (ℤ → ZMod p × ZMod p), (e : Xp p → ℤ → ZMod p × ZMod p) = acCoord ∧
    ∀ (x : Xp p) (hx : shift (x : ℤ → Heis p) ∈ Xp p), e ⟨shift x, hx⟩ = shift (e x)

/-- 3. Closure of the commutator subgroup `⁅X_p, X_p⁆` (taken in `ℤ → Heis p`) is exactly the
centre-valued sequences. -/
def Claim_commutator (p : ℕ) : Prop :=
  closure ((⁅Xp p, Xp p⁆ : Subgroup (ℤ → Heis p)) : Set (ℤ → Heis p)) = centralSeq p

/-- 4. Points of `X_p` with finitely many non-identity coordinates are dense in `X_p`
(homoclinic group dense — the Boyle–Schraudner c.p.e. criterion; the criterion itself is not
formalized). -/
def Claim_homoclinicDense (p : ℕ) : Prop :=
  (Xp p : Set (ℤ → Heis p)) ⊆ closure {x | x ∈ Xp p ∧ {n : ℤ | x n ≠ 1}.Finite}

/-- 5. (17.1, equal-entropy reading.)  No finite group `H` of order `p²` (`= exp h(X_p)`) is
the alphabet of an algebraic Bernoulli factor of `X_p`. -/
def Claim_17_1 (p : ℕ) : Prop :=
  ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
    Nat.card H = p ^ 2 → ¬ IsAlgFactor (Xp p) (Bernoulli H)

/-- 6. (17.2.)  `X_p` is not weakly algebraically equivalent to any Bernoulli group shift. -/
def Claim_17_2 (p : ℕ) : Prop :=
  ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
    ¬ WeaklyAlgEquiv (Xp p) (Bernoulli H)

/-- The full package, for every prime `p`. -/
def HeisClaim : Prop :=
  ∀ p : ℕ, p.Prime →
    Claim_groupShift p ∧ Claim_fullShift p ∧ Claim_commutator p ∧ Claim_homoclinicDense p ∧
      Claim_17_1 p ∧ Claim_17_2 p

/-! ## Sanity checks (instances and non-degeneracy of the definitions) -/

example (p : ℕ) : DiscreteTopology (Heis p) := inferInstance
example (p : ℕ) [NeZero p] : Finite (Heis p) := by
  have : Function.Injective (fun x : Heis p => (x.a, x.b, x.c)) := by
    intro x y h; simp only [Prod.mk.injEq] at h; ext <;> simp [h]
  exact Finite.of_injective _ this
example (p : ℕ) [NeZero p] : CompactSpace (ℤ → Heis p) := by
  have : Finite (Heis p) := by
    have : Function.Injective (fun x : Heis p => (x.a, x.b, x.c)) := by
      intro x y h; simp only [Prod.mk.injEq] at h; ext <;> simp [h]
    exact Finite.of_injective _ this
  infer_instance
example (p : ℕ) : IsTopologicalGroup (ℤ → Heis p) := inferInstance
example (p : ℕ) : DiscreteTopology (ZMod p × ZMod p) := inferInstance
/-- `Heis 2` is nonabelian (so the product is not the componentwise one). -/
example : (⟨1, 0, 0⟩ : Heis 2) * ⟨0, 1, 0⟩ ≠ ⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ := by
  intro h; have := congrArg Heis.c h; simp at this
/-- The shift genuinely moves coordinates. -/
example : shift (fun n : ℤ => n) 0 = 1 := rfl
/-- The identity map of a Bernoulli shift is an algebraic factor map (definition is satisfiable). -/
example (H : Type) [Group H] [TopologicalSpace H] :
    IsAlgFactorMap (MonoidHom.id (Bernoulli H)) :=
  ⟨continuous_id, Function.surjective_id, fun _ _ => rfl⟩

end HeisShift
