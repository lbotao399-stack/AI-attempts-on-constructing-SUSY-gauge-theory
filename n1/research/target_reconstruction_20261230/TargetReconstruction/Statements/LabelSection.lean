import TargetReconstruction.Statements.TargetCutoffs
import TargetReconstruction.Statements.PointsFromWords

/-!
# A section that fixes the labels of the target: statements (Steps 14 and 17)

**The gap** (named by upstream in #2339). The lattice gives fields for *raw* labels `R`. All rotations act only on the quotient `V` of `R` by the labels whose field vanishes in infinite volume. To speak about labels `v : V` at a fixed
period
one has to choose a raw label `σ v`. `OneLatticeInputs` asks two things of the same choice: the labels of the target are the raw labels of `Paper.latticeField`, exactly at each cutoff (`target`), and the right angles and the
reflection hold at each period with the operations of `V` (`turns`, `positive`). A label that vanishes in infinite volume need not vanish at a period, so an arbitrary equivariant section does not give the first, and a section
with prescribed values does not give the second.

**The answer, on paper.** Both hold for one section. The right angles, the parity and the reflection act on `R` through a finite group `E`, linearly or antilinearly. Let `B` be the span of the raw labels of the target. If `B` is stable under `E` and no label
of `B` except `0` vanishes in `V`, there is a linear section `s` with `s (π b) = b` for `b ∈ B`. The average `σ v = |E|⁻¹ ∑ g, g⁻¹ • s (g • v)` is linear, since the two conjugations cancel; it is a section, it commutes with `E`, and each term fixes
`B`. The group and the raw labels do not depend on the period or the cutoff. So one section serves all periods.
Without the values on `B` this is the section of packet 201, §2.

**What is used of the lattice.**
* `B` is stable as a space of *labels*. The lattice fields of `Paper.Target` with one forward plaquette are not stable at a cutoff. This is no contradiction: `rotation` below is asked only for the correlations after the limit of the cutoff at a fixed
  period (packet 211, `actual-forward-face-right-angle-same-Z.md`, §3 and §4).
* `faithful`: no combination of the target fields vanishes in infinite volume, except those that are zero already by the antisymmetry of the field strength. In the notes: Schedule short distance, Theorem 3
  ("all 6 fields of dimension 3 and all 24 fields of dimension 7/2 are independent"). This is sufficient. If a target label vanished in infinite volume and
  its raw field did not vanish at a cutoff, no choice of `σ` would give `target` for this `V`.

This file has definitions only. Nothing about the lattice is proved here; `RawFields` is an input.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

/-- **An equivariant section with prescribed values.** `E` is a finite group that acts on `R`; `g` is linear over the automorphism `s g` of the complex numbers.
The kernel of `π` is stable, so `E` acts on `V` too. -/
def SectionFixing : Prop :=
  ∀ (E R V : Type) [Group E] [Finite E] [AddCommGroup R] [Module ℂ R] [AddCommGroup V] [Module ℂ V] [DistribMulAction E R] (s : E →* (ℂ ≃+* ℂ)) (π : R →ₗ[ℂ] V) (B : Submodule ℂ R),
    (∀ (g : E) (z : ℂ) (r : R), g • (z • r) = s g z • g • r) → Function.Surjective π → (∀ (g : E) r, π r = 0 → π (g • r) = 0) →
    (∀ (g : E), ∀ b ∈ B, g • b ∈ B) → (∀ b ∈ B, π b = 0 → b = 0) →
      ∃ σ : V →ₗ[ℂ] R, (∀ v, π (σ v) = v) ∧ (∀ (g : E) r, σ (π (g • r)) = g • σ (π r)) ∧ ∀ b ∈ B, σ (π b) = b

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- **Lattice fields with raw labels.** `t` are the labels of the target in `V` (`timed j` in `OneLatticeInputs`), `p m` the periods, `N m n` the numbers of sites. At the period `p m` the fields `Φ m n` may be cut to labels of bounded dimension, if the cut commutes
with `E` and keeps the labels of the target. -/
structure RawFields (o : Ops V) (t : (Field → ℂ) →ₗ[ℂ] V) (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Field Field ℂ) where
  R : Type
  E : Type
  [group : AddCommGroup R]
  [module : Module ℂ R]
  [mul : Group E]
  [finite : Finite E]
  [action : DistribMulAction E R]
  s : E →* (ℂ ≃+* ℂ)
  semilinear : ∀ (g : E) (z : ℂ) (r : R), g • (z • r) = s g z • g • r
  /-- The label in infinite volume. -/
  π : R →ₗ[ℂ] V
  onto : Function.Surjective π
  kernel : ∀ (g : E) r, π r = 0 → π (g • r) = 0
  /-- The parity is in `E`. -/
  P : E
  par : ∀ r, π (P • r) = o.par (π r)
  /-- The fields. The clauses are those of `SiteFields`. -/
  Φ : ∀ m n, R →ₗ[ℂ] (Lattice (N m n) → GaugeField (N m n * 2) → Grassmann (N m n))
  tame : ∀ m n r x (l : Grassmann (N m n) →ₗ[ℂ] ℂ), Measurable (fun U => l (Φ m n r x U)) ∧ ∃ C, ∀ U, ‖l (Φ m n r x U)‖ ≤ C
  parity : ∀ m n r x U, Φ m n (P • r) x U = gluinoParity (Φ m n r x U)
  step : ∀ m n μ r x U, stepGluino μ (Φ m n r x (stepLinks μ U)) = open Classical in Φ m n (if AtSeam μ x then P • r else r) (x + unitStep μ) U
  /-- The raw labels of the target. -/
  b : (Field → ℂ) →ₗ[ℂ] R
  label : ∀ u, π (b u) = t u
  faithful : ∀ u, t u = 0 → b u = 0
  stable : ∀ (g : E) u, ∃ u', g • b u = b u'
  target : ∀ m n l x U, Φ m n (b (Pi.single l 1)) x U = ∑ k, Z m n l k • latticeField x U k
  /-- The correlations at the periods, after the limit of the cutoff. -/
  S : ℕ → Word R → ℂ
  cutoffs : ∀ m w, Separate (p m) w → Tendsto (fun n => expectation (β m n) c fun U => (w.map fun e => ∑ x : Lattice (N m n), ((p m / N m n : ℝ) : ℂ)^4 •
    (wrapped (p m) true e.2 (position (p m / N m n) x) • Φ m n e.1 x U + wrapped (p m) false e.2 (position (p m / N m n) x) • Φ m n (P • e.1) x U)).prod) atTop (𝓝 (S m w))
  /-- The right angles, at each period. The element of `E` does not depend on the period. -/
  rotation : ∀ A B : SL2, RightAngle A B → ∃ g : E, (∀ r, π (g • r) = o.rot (A,B) (π r)) ∧ ∀ m (w w' : Word R), Separate (p m) w →
    List.Forall₂ (fun e e' => e'.1 = g • e.1 ∧ ∀ x x' : Space, quaternion x' = A.val * quaternion x * B.valᵀ → e'.2 x' = e.2 x) w w' → S m w' = S m w
  /-- Reflection positivity, at each period. -/
  reflection : ∃ θ : E, (∀ r, π (θ • r) = o.star (π r)) ∧ ∀ m k (a : Fin k → ℂ) (w w' : Fin k → Word R),
    (∀ i, Separate (p m) (w i) ∧ ∀ e ∈ w i, ∀ x ∈ tsupport e.2, -(p m / 2) < x 3 ∧ x 3 < 0) →
    (∀ i, List.Forall₂ (fun e e' => e'.1 = θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x)) (w i) (w' i).reverse) → ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ l, conj (a i) * a l * S m (w' i ++ w l) = r
  many : ∀ A : Finset R, ∃ (C : ℝ) (K j : ℕ), ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word R), 0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
    (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
      ‖S m w‖ ≤ Real.exp (C * p m ^ 4) * (w.map fun e => C / ε ^ K * (Finset.range (j+1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod
attribute [instance] RawFields.group RawFields.module RawFields.mul RawFields.finite RawFields.action

/-- **From raw labels to labels in infinite volume.** The conclusion has the clauses `target`, `cutoffs`, `turns`, `remaining` of `OneLatticeInputs`, for the same fields `F` and correlations `C`.
`F` and `C` are the raw fields and correlations at the labels `σ v`. So the last clause gives `words.limit`, if the raw correlations converge to `W` at the labels in infinite volume. The two hypotheses on `o` are identities of the
operations on `V` (on paper: Schedule reflection §5, Schedule symmetry §9 (b); packet 201, `actual-periodic-quotient-equivariant-section.md`, §1). -/
def FieldsFromRaw : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (t : (Field → ℂ) →ₗ[ℂ] V) (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Field Field ℂ),
    (∀ v, o.star (o.star v) = v) → (∀ A B A' B' : SL2, RightAngle A B → IsConj B A' → IsConj A B' → ∀ v, o.star (o.rot (A,B) v) = o.rot (A',B') (o.star v)) →
    Tendsto p atTop atTop → (∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ) → ∀ X : RawFields o t c p N β Z,
      ∃ σ : V →ₗ[ℂ] X.R, (∀ v, X.π (σ v) = v) ∧ ∃ (F : ∀ m n, SiteFields o (N m n)) (C : ℕ → Word V → ℂ),
        (∀ m n v x U, (F m n).φ v x U = X.Φ m n (σ v) x U) ∧ (∀ m w, C m w = X.S m (w.map fun e => (σ e.1, e.2))) ∧ (∀ m n, (F m n).IsTarget t (Z m n)) ∧
        (∀ m w, Separate (p m) w → Tendsto (fun n => (F m n).value (p m) (β m n) c w) atTop (𝓝 (C m w))) ∧ (∀ m, TurnLaws o (p m) (C m)) ∧ Remaining o p C ∧
        ∀ W : Word V → ℂ, (∀ w : Word X.R, Disjoined w → Tendsto (fun m => X.S m w) atTop (𝓝 (W (w.map fun e => (X.π e.1, e.2))))) →
          ∀ w, Disjoined w → Tendsto (fun m => C m w) atTop (𝓝 (W w))

end
end TargetReconstruction
