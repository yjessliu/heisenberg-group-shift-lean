# A nonabelian group shift with no equal-entropy algebraic Bernoulli factor: a Lean proof (Boyle's Questions 17.1 and 17.2)

> **Status.** Proved by Claude (Anthropic) agents in a human-designed research program. The mathematics, the Lean code and this README
> were produced by Claude agents in an automated research program. No human expert has checked the mathematics.
> The Lean statement was reviewed against the mathematics by an independent AI reviewer (verdict: faithful), and the
> Lean kernel checks the proof. What is *not* formalized is listed below. Novelty is provisional.
> Write-up with the full argument and the literature search: to be linked here once the companion archive of write-ups is public.

This repository contains a Lean 4 + Mathlib proof that, for every prime p, the Heisenberg group shift X_p is a
nonabelian group shift, topologically a full p²-shift, with no algebraic factor map onto a Bernoulli group shift H^ℤ
with |H| = p², and not weakly algebraically equivalent to any Bernoulli group shift.

## The questions

M. Boyle, *Open problems in symbolic dynamics*, Contemp. Math. 469 (2008), §17:

> **Question 17.1.** Does every nonabelian group shift factor algebraically onto a Bernoulli group shift?
>
> **Question 17.2.** Is every nonabelian group shift weakly algebraically equivalent to a Bernoulli group shift?

As printed, 17.1 is answered yes by the one-point group and 17.2 no by a finite group with trivial shift. The intended
forms come from Boyle–Schraudner, *ℤ^d group shifts and Bernoulli factors* (ETDS 2008), who prove both statements for
*abelian* group shifts (Thms 6.5 and 7.1; Thm 7.1 assumes completely positive entropy, c.p.e.) and write "We do not know
if the abelian hypothesis in Theorem 7.1 is necessary", and from Boyle's lecture slides on that paper: "must a
nonabelian group shift have an equal entropy algebraic Bernoulli factor?"

**Answer.** No to the equal-entropy form of 17.1 (even with c.p.e.), and the abelian hypothesis in Boyle–Schraudner
Thm 7.1 is necessary (17.2). **Scope:** X_p does factor algebraically onto the full p-shift (x ↦ (a(x_n))_n), so the
weakest reading of 17.1 ("some nontrivial algebraic Bernoulli factor") is not refuted here.

Terms (Boyle–Schraudner, d = 1): a *group shift* is a closed subgroup X ≤ G^ℤ (G finite) with σX = X; a *Bernoulli
group shift* is H^ℤ (H finite), of entropy log|H|; an *algebraic factor map* is a continuous, surjective,
shift-commuting group homomorphism; X and Y are *weakly algebraically equivalent* if each is an algebraic factor of the
other.

## The example

Heis(p) is the set of triples (a, b, c) mod p with

    (a, b, c)·(a', b', c') = (a + a', b + b', c + c' + a·b').

Its commutator is [(a,b,c),(a',b',c')] = (0, 0, ab' − a'b), and its centre is {(0,0,c)}. For p = 2 it is the
dihedral group of order 8.

    X_p = { x ∈ Heis(p)^ℤ : b(x_n) = a(x_{n+1}) for all n }.

Why it works: the closed commutator subgroup of X_p is the set of centre-valued sequences, of entropy log p, while
h(X_p) = log p², and every group of order p² is abelian. An algebraic factor map onto an abelian H^ℤ kills the
commutator subgroup, so it can carry at most entropy log p.

## The statement

Everything the theorem depends on is in [`Heis/Statement.lean`](Heis/Statement.lean), which imports only Mathlib.
Excerpt:

```lean
def IsGroupShift {G : Type*} [Group G] [TopologicalSpace G] (X : Subgroup (ℤ → G)) : Prop :=
  IsClosed (X : Set (ℤ → G)) ∧ ∀ x : ℤ → G, x ∈ X ↔ shift x ∈ X

def IsAlgFactorMap ... (φ : X →* Y) : Prop :=
  Continuous φ ∧ Function.Surjective φ ∧
    ∀ (x : X) (hx : shift (x : ℤ → G) ∈ X), ((φ ⟨shift x, hx⟩ : Y) : ℤ → H) = shift (φ x : ℤ → H)

def WeaklyAlgEquiv ... (X : Subgroup (ℤ → G)) (Y : Subgroup (ℤ → H)) : Prop :=
  IsAlgFactor X Y ∧ IsAlgFactor Y X

def Xp (p : ℕ) : Subgroup (ℤ → Heis p) where
  carrier := {x | ∀ n : ℤ, (x n).b = (x (n + 1)).a}
  ...

def Claim_17_1 (p : ℕ) : Prop :=
  ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
    Nat.card H = p ^ 2 → ¬ IsAlgFactor (Xp p) (Bernoulli H)

def Claim_17_2 (p : ℕ) : Prop :=
  ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
    ¬ WeaklyAlgEquiv (Xp p) (Bernoulli H)

def HeisClaim : Prop :=
  ∀ p : ℕ, p.Prime →
    Claim_groupShift p ∧ Claim_fullShift p ∧ Claim_commutator p ∧ Claim_homoclinicDense p ∧
      Claim_17_1 p ∧ Claim_17_2 p
```

`Heis p` is a `structure` with its own product, so it does not inherit the componentwise (abelian) product.
The proof is `theorem heisClaim : HeisClaim` in [`Heis/Main.lean`](Heis/Main.lean).

For every prime p, `HeisClaim` says:

1. X_p is a group shift (closed, x ∈ X_p ↔ σx ∈ X_p) and is nonabelian.
2. x ↦ (a(x_n), c(x_n))_n is a shift-commuting homeomorphism of X_p onto the full p²-shift ℤ → ZMod p × ZMod p
   (not a group homomorphism).
3. The closure of the commutator subgroup of X_p is exactly the set of centre-valued sequences {a = b = 0}.
4. Finitely supported points (homoclinic points) are dense in X_p.
5. (17.1) No finite group H with |H| = p² admits an algebraic factor map X_p → H^ℤ.
6. (17.2) For no finite group H are X_p and H^ℤ weakly algebraically equivalent.

## What is NOT formalized

- **Entropy.** Entropy is not defined in the code. Item 5 says "|H| = p²". It means "equal entropy" through the
  standard facts h(H^ℤ) = log|H| and invariance of entropy under the conjugacy of item 2.
- **c.p.e.** Item 4 is the hypothesis of Boyle–Schraudner Prop. 2.5(4) (for group shifts, homoclinic points dense ⇔
  c.p.e.), which is cited, not proved here. (A direct argument: Haar measure of X_p is the uniform product measure in
  the coordinates (a, c), so (X_p, Haar) is a Bernoulli shift.)
- Item 6 uses no entropy: the code proves |H| = p² by counting blocks, then applies item 5.
- The second example of the write-up (constant-sign sequences in S₃^ℤ, which has no nontrivial algebraic Bernoulli
  factor but is not c.p.e.) and the ℤ^d versions are not formalized.

## How to check it

```sh
# needs elan (https://github.com/leanprover/elan)
lake exe cache get     # download prebuilt Mathlib
lake build
lake env lean Axioms.lean
```

The last command prints

    'HeisShift.heisClaim' depends on axioms: [propext, Classical.choice, Quot.sound]

i.e. only Lean's three standard axioms: no `sorry`, no `native_decide`, no added axioms.
Toolchain: `leanprover/lean4:v4.37.0-rc1`; Mathlib at the revision pinned in `lake-manifest.json`.

## The proof in plain words

1. **Window lemma** (`Heis/Window.lean`). If φ is a continuous shift-commuting homomorphism into H^ℤ (H discrete),
   the set {x : φ(x)₀ = 1} is an open neighbourhood of the identity, so it contains every x that is the identity on
   some window [−r, r]. Hence φ(x) on [0, n) depends only on x on [−r, n + r). (No compactness and no
   Curtis–Hedlund–Lyndon theorem are used.)
2. **Commutators** (`Heis/Basic.lean`). The commutator of the point with a-sequence A and the constant point
   (1, 1, 0) is the central sequence with c-sequence A_n − A_{n+1}. Taking A as partial sums of a target sequence
   reaches every central sequence on any half-line (−∞, N); letting N → ∞ gives every central sequence in the closure.
3. **Item 5.** |H| = p² makes H abelian (Mathlib: `IsPGroup.isMulCommutative_of_card_eq_prime_sq`), so φ kills all
   commutators, hence every central sequence. Then φ(x) on [0, n) depends only on the a-values of x on a window of
   length n + 2r + 1, so p^{2n} = |H|^n ≤ p^{n+2r+1}, which is false for n = 2r + 2.
4. **Item 6.** Factor maps both ways give |H|^n ≤ (p²)^n·C and (p²)^n ≤ |H|^n·C' for all n, so |H| = p², and item 5
   applies.

| File | Content |
|---|---|
| `Heis/Statement.lean` | definitions, `HeisClaim`, sanity checks (frozen statement) |
| `Heis/Basic.lean` | items 1–4 |
| `Heis/Window.lean` | window lemma, block counting, growth lemma |
| `Heis/Main.lean` | items 5 and 6, and `heisClaim` |
| `Axioms.lean` | `#print axioms` |

## Credits and context

- The questions are Boyle's (OPSD 2008, §17) and Boyle–Schraudner's (ETDS 2008, §7).
- The example and its proof were found by AI agents and checked by two independent AI referees, who derived the
  proofs themselves before reading the authors' proof; a third AI referee checked the S₃ example.
- The argument is short (abelianisation, entropy, and "groups of order p² are abelian") and may be known to experts.
  Closed sources that were not read: F. Fagnani, Adv. Math. 127 (1997); B. Kitchens, ETDS 7 (1987); B. Kitchens and
  K. Schmidt, ETDS 9 (1989); the published version of Boyle–Schraudner (the 2007 preprint was read).
- The obstruction is invisible to Kitchens' topological classification of ℤ group shifts: X_p is topologically a full
  shift.

The formalization verifies correctness of the stated claims; it is not a claim of novelty.

## The paper

The accompanying note is in `paper/` (`heisenberg-group-shift.pdf`, LaTeX source `.tex`); it is the version posted as aiXiv:2612.02577 v1 (https://aixiv.online/abs/2612.02577).

## Use of generative AI

The example, the proofs, the Lean code and this README were produced by AI agents (Anthropic Claude models, run in
Claude Code) in December 2026. Literature searches were AI-run. Trust in the formal statements rests on the Lean check
above, which anyone can rerun; trust in the reading of the questions and in the informal bridges (entropy, c.p.e.) rests
on the write-up and the AI referees.

## Authorship

Proved by Claude (Anthropic) agents in a human-designed research program.

## License

Apache License 2.0 (see `LICENSE`).

## Author

Jessica Liu, CUNY Graduate Center.
