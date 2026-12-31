import TargetReconstruction.Statements.PeriodicInputs

/-!
# The two clauses on the rotations of the labels are no inputs: statement

`PointLimit` has two clauses about all rotations of the labels: `null_rot` (a label whose field is zero stays so) and `star_rot` (the adjoint of a turned label). `LabelsFromPeriods` says that both follow from the other inputs. It is closed.

At the right angles they are exact on a torus: `null_rot` follows from the symmetry `rotation`, and `star_rot` is `PeriodicLaws.star_rot`. The other rotations do not occur on a torus.

**The proof on paper.** `QuarterAngles` is `RightAngles` with `star_rot` for right angles only and without `null_rot`.

1. The periods give `QuarterAngles` (`QuarterFromPeriods`), by the proof of `RightAnglesFromPeriods`.
2. The proof of the laws of the stress tensor uses both clauses at right angles only: at `(-1,-1)`, which is the parity, and for the frames of the axes. So it holds with `QuarterAngles` (`StressFromQuarter`).
3. `null_rot`, generators. Let the field of `v` be zero. Then the flux in the clause `spin` around `v` is zero, so the field of `S ρ σ v` is a number, and by `mean` this number is zero.
4. `star_rot`, generators. The reflection exchanges a word and its adjoint, with a complex conjugation. This is a law of smeared words with decreasing times. For the functions it follows at points with different times, and by continuity at all different points. Put it into
   the clause `spin`. With `StressLaws.star` the flux of the angular current around `v` becomes `e` times the flux around `o.star v`, where `e = -1` if one of `ρ`, `σ` is the time and `e = 1` otherwise. So the field of `o.star (S ρ σ v) - e • S ρ σ (o.star v)` is a number, and
   by `mean` this number is zero.
5. Groups. An orbit of `o.rot` spans a finite-dimensional space, and on it `S ρ σ` agrees with the generator of the turns, up to labels with field zero. Integration of 3 and 4 along the turns of the six planes gives both clauses for unitary matrices. The correlations
   of `o.rot g v` are polynomials in the entries of `g`, and a polynomial that vanishes on `SU(2) × SU(2)` vanishes on `SL(2,ℂ) × SL(2,ℂ)`.

**No circle.** Neither the cone nor any rotation of the correlations by other angles is used. `LabelsFromPeriods` comes before Step 19 (b), and the present proofs of the cone and of Step 17 can use the two clauses.

This file has definitions only, except for the composition.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- **`RightAngles` with right angles also for the labels.** The clause `null_rot` is left out, `star_rot` is asked for right angles only, and all other clauses are the same. -/
structure QuarterAngles (o : Ops V) (G : Points V) : Prop where
  empty : ∀ y v, G 0 y v = 1
  /-- Smooth functions at different points (Step 17; for its source see `Statements/PeriodicLimit.lean`). -/
  smooth : ∀ k v, ContDiffOn ℝ ∞ (fun y => G k y v) {y | Function.Injective y}
  /-- Statistics: neighbours can be exchanged. -/
  even : ∀ k (i j : Fin k), i.val + 1 = j.val → ∀ v y, Function.Injective y → o.par (v i) = v i →
    G k (y ∘ Equiv.swap i j) (v ∘ Equiv.swap i j) = G k y v
  odd : ∀ k (i j : Fin k), i.val + 1 = j.val → ∀ v y, Function.Injective y → o.par (v i) = -v i → o.par (v j) = -v j →
    G k (y ∘ Equiv.swap i j) (v ∘ Equiv.swap i j) = -G k y v
  /-- Translations (Step 15, *paper*). -/
  translation : ∀ k (a : Space) y v, Function.Injective y → G k (fun j => y j + a) v = G k y v
  /-- The right angles only. They are symmetries of the lattice (Step 15, *paper*). That the signed action of the lattice on the renormalized fields is the action `o.rot` at the right angles is the paragraph
  "Quarter turns on the common coefficient space" of Step 17, *paper*. It is an input here. -/
  rotation : ∀ k (A B : SL2), RightAngle A B → ∀ y y' : Fin k → Space, Function.Injective y → (∀ j, quaternion (y' j) = A.val * quaternion (y j) * B.valᵀ) →
    ∀ v, G k y' (fun j => o.rot (A,B) (v j)) = G k y v
  /-- Reflection positivity (Step 18), reality, and a bound for large times. -/
  positive : ∀ n (c : Fin n → ℂ) (w w' : Fin n → Word V), (∀ i, Past (w i)) → (∀ i, Reflected o (w i) (w' i)) →
    0 ≤ (form G c c w' w).re
  real : ∀ w w', Decreasing w → Reflected o w w' → value G w' = conj (value G w)
  bounded : ∀ (w w' : Word V) (wt : ℝ → Word V), Past w → Reflected o w w' → (∀ t ≥ 0, Earlier t w (wt t)) →
    ∃ C : ℝ, ∀ t ≥ 0, ‖value G (w' ++ wt t)‖ ≤ C
  /-- The operations agree with each other up to labels whose field is zero. -/
  null_star : ∀ v, IsNull G v → IsNull G (o.star v)
  star_star : ∀ v, IsNull G (o.star (o.star v) - v)
  star_rot : ∀ A B A' B' : SL2, RightAngle A B → IsConj B A' → IsConj A B' → ∀ v, IsNull G (o.star (o.rot (A,B) v) - o.rot (A',B') (o.star v))
  /-- Energy bounds (Step 20): a field near time zero between two vectors at the distance `ε` from it has a norm that grows at most like a power
  of `1/ε`. -/
  bound : ∀ v, ∃ (N : ℕ) (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ ε, 0 < ε → ε ≤ 1 → ∀ h : Test, HasCompactSupport h →
    (∀ x ∈ tsupport h, |x 3| ≤ ε/2) → ∀ n m (c : Fin n → ℂ) (d : Fin m → ℂ) (w w' e : Fin n → Word V) (u u' e' : Fin m → Word V),
      (∀ i, Past (w i) ∧ Reflected o (w i) (w' i) ∧ ∃ l, Earlier ε (w i) l ∧ Reflected o l (e i)) →
      (∀ j, Past (u j) ∧ Reflected o (u j) (u' j) ∧ Earlier ε (u j) (e' j)) →
      ‖form G c d e fun j => (v,h) :: e' j‖ ≤ C / ε^N * s.sup (schwartzSeminormFamily ℂ Space ℂ) h *
        √(form G c c w' w).re * √(form G d d u' u).re

/-- `PointLimit` without the two clauses on the labels. -/
structure SmoothLimit (G : Points V) (S : ℕ → Word V → ℂ) : Prop where
  limit : ∀ w, Timed w → Tendsto (fun i => S i w) atTop (𝓝 (value G w))
  smooth : ∀ k v, ContDiffOn ℝ ∞ (fun y => G k y v) {y | Function.Injective y}

/-! ## The closed statements -/

/-- `RightAnglesFromPeriods` without the two clauses. -/
def QuarterFromPeriods : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (p : ℕ → ℝ) (C : ℕ → Word V → ℂ),
    PeriodicLaws o p C → SmoothLimit G C → QuarterAngles o G

/-- `StressFromCurrent` with the weaker premise. -/
def StressFromQuarter : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ) (G : Points V)
    (R : Fin 4 → V) (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ),
    QuarterAngles o G → TargetLabels o o' j → LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w → UpperFluxLaws o G j δ z y →
      CurrentLaws o G j d δ z y R S n → StressLaws o G (stressOf o j δ z y) S n

/-- **All rotations of the labels from the stress tensor.** The cone is no premise. -/
def LabelsFromStress : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ),
    QuarterAngles o G → StressLaws o G T S n →
      (∀ g v, IsNull G v → IsNull G (o.rot g v)) ∧
      ∀ A B A' B' : SL2, IsConj B A' → IsConj A B' → ∀ v, IsNull G (o.star (o.rot (A,B) v) - o.rot (A',B') (o.star v))

/-- **The two clauses from the other inputs.** The premises are clauses of `PeriodicInputs`. -/
def LabelsFromPeriods : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ) (G : Points V)
    (R : Fin 4 → V) (n : Fin 4 → Fin 4 → V → ℂ) (p : ℕ → ℝ) (C : ℕ → Word V → ℂ),
    PeriodicLaws o p C → SmoothLimit G C → VariationLaws o G j d δ z y R n → TargetLabels o o' j →
      LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w → UpperFluxLaws o G j δ z y → PointLimit o G C

/-! ## The composition -/

theorem labelsFromPeriods_of (h₁ : QuarterFromPeriods) (h₂ : StressFromQuarter) (h₃ : LabelsFromStress) (g : GeneratorOfRot) : LabelsFromPeriods := by
  intro V _ _ o o' j d δ z y w G R n p C P L A T l F
  have Q := h₁ V o G p C P L
  have r := h₃ V o G _ _ n Q (h₂ V o o' j d δ z y w G R _ n Q T l F (A.toCurrent g))
  exact ⟨L.limit, L.smooth, r.1, r.2⟩

/-- The new premise is weaker than the old one. -/
theorem RightAngles.toQuarter {o : Ops V} {G : Points V} (h : RightAngles o G) : QuarterAngles o G where
  empty := h.empty
  smooth := h.smooth
  even := h.even
  odd := h.odd
  translation := h.translation
  rotation := h.rotation
  positive := h.positive
  real := h.real
  bounded := h.bounded
  null_star := h.null_star
  star_star := h.star_star
  star_rot := fun A B A' B' _ => h.star_rot A B A' B'
  bound := h.bound

end
end TargetReconstruction
