import TargetReconstruction.Statements.AuxiliaryTwist
import TargetReconstruction.Statements.AuxiliarySplit

/-!
# A split of `AuxiliaryTwist` into closed statements

**This file only has statements.** `Twisted/Compose.lean` proves the composition. No node is an estimate; all are statements about finitely many integrals or finite matrices.

**The route.** The gluino gets one sign for each axis, `s : Fin 4 → Bool`: `true` is antiperiodic (as in `auxIntegral`), `false` is periodic (as in `twistedAuxIntegral`). One reflection, across the planes `x₃ = 0` and `x₃ = N`
of Step 5, changes the sign of the axis 3 from periodic to antiperiodic and does not lower the integral. The other axes are brought to the place of the axis 3 by an exchange of two axes.

Why one reflection compares the two signs: give each half the index `(i,σ)` with a sign `σ`. The two halves are joined at the seam by the hopping terms that cross the plane; let the sign of these terms be that of the antiperiodic gluino times `σ τ`.
The operator of the flow still splits as in `HeatSplit`, with `V (i,σ) = σ V i`, so the family stays a Gram matrix (`SignedHeatSplit`; `HeatFlow`, `FlowGram`, `MassGram`, `BerezinGram` are used as they are). The diagonal
in `σ` is the antiperiodic integral, the other entries are the periodic one.

The flux goes with the first exchange, of the axes 0 and 3 (`SwapFlux`): it then sits at the corners `x₁ = x₃ = 0` of the (1,3) planes. The links `(x,1)` with `x₁ = x₃ = 0` lie in the plane of the reflection. Their change of sign (`flipLinks`) changes
exactly the corner plaquettes on each side of the plane, and it changes no plaquette in the plane, since those have none or two of these links. So the integrand with flux is `K(B) h(p,B) h(p',-B) f₋(p,p',B)`, and the pair of the indices `(p,+)`, `(p',-)`
in the form with the weights `h(p,σB)` gives it (`HaarTwist`). The gluino does not see these links at all: its links start at sites with odd coordinates. All later steps are without flux.

    twisted (flux, P P P P) = (corner flux, P P P P) ≤ (P P P A) = (A P P P) ≤ (A P P A) = (A A P P) ≤ (A A P A) = (A A A P) ≤ (A A A A)
-/

namespace TargetReconstruction.Step05
open Matrix Complex MeasureTheory Paper
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-! ## The gluino with one sign for each axis -/

/-- The hopping term: antiperiodic with the seam of `auxIntegral` if `s i`, periodic if not. -/
def signedHopping (s : Fin 4 → Bool) (U : GaugeField N) (i : Fin 4) : FieldOp N := if s i then hopping (seam N) U i else periodicHopping U i
/-- As `hermitianWilson` and `periodicHermitian`. -/
def signedHermitian (s : Fin 4 → Bool) (U : GaugeField N) : FieldOp N :=
  onSpin gammaFive * (-1 + ∑ i, ((1 - (1/2:ℝ) • (signedHopping s U i + star (signedHopping s U i))) + onSpin (gamma i) * ((1/2:ℝ) • (signedHopping s U i - star (signedHopping s U i)))))
/-- As `auxOperator` and `periodicAuxOperator`. -/
def signedOperator (u m : ℝ) (s : Fin 4 → Bool) (U : GaugeField N) : FieldOp N :=
  (m:ℂ) • 1 + (1/2:ℝ) • (1 + onSpin gammaFive * cfc (fun h : ℝ => Real.tanh (u*h/2)) (signedHermitian s U))
/-- As `auxWeight` and `periodicAuxWeight`. -/
def signedWeight (u : ℝ) (s : Fin 4 → Bool) (U : GaugeField N) : ℝ :=
  Real.exp ((trace (cfc (fun h : ℝ => Real.log (Real.cosh (u*h/2))) (signedHermitian s U))).re / 2)
/-- The integral over the gluino, as a function of the links of the gauge field. -/
def signedIntegrand (u m : ℝ) (s : Fin 4 → Bool) (U : GaugeField (N*2)) : ℂ :=
  (signedWeight u s (fermionLinks U) : ℂ) * berezin (gaussian (onSpin chargeConj * signedOperator u m s (fermionLinks U)))
/-- The operator with the seam of the axis 3 in the plane of the reflection. A periodic axis has no seam to move. -/
def signedMoved (s : Fin 4 → Bool) (U : GaugeField N) : FieldOp N :=
  if s 3 then rowSign N * signedHermitian s U * rowSign N else signedHermitian s U

/-! ## The flux at the corners of the (1,3) planes -/

/-- The factor at the plaquette with corner `x` in the plane `(i,j)`. -/
def cornerSign (x : Lattice N) (i j : Fin 4) : SU2 := if i = 1 ∧ j = 3 ∧ x 1 = 0 ∧ x 3 = 0 then minusOne else 1
/-- `twistedWeight` with the axes 0 and 3 exchanged. -/
def cornerWeight (β : ℝ) (c : SU2 → ℝ) (U : GaugeField N) : ℝ :=
  ∏ p : Lattice N × Fin 4 × Fin 4, if p.2.1 < p.2.2 then
    Real.exp (β/2 * (trace (cornerSign p.1 p.2.1 p.2.2 * plaquette U p.1 p.2.1 p.2.2).val).re) * c (cornerSign p.1 p.2.1 p.2.2 * plaquette U p.1 p.2.1 p.2.2) else 1
/-- The change of sign of the links `(x,1)` with `x₁ = x₃ = 0`; they lie in the plane `x₃ = 0`. -/
def flipLinks (U : GaugeField N) : GaugeField N := fun e => if e.2 = 1 ∧ e.1 1 = 0 ∧ e.1 3 = 0 then minusOne * U e else U e
/-- With flux (`b = true`) or without. -/
def boxWeight (b : Bool) (β : ℝ) (c : SU2 → ℝ) (U : GaugeField N) : ℝ := if b then cornerWeight β c U else wilsonWeight β c U
/-- The integral with the signs `s`, with or without the flux at the corners of the (1,3) planes. -/
def signedIntegral (N : ℕ+) (b : Bool) (β : ℝ) (c : SU2 → ℝ) (u m : ℝ) (s : Fin 4 → Bool) : ℂ :=
  ∫ U : GaugeField (N*2), (boxWeight b β c U : ℂ) * signedIntegrand u m s U ∂gaugeMeasure (N*2)

/-! ## The nodes for the gluino, for all signs of the axes -/

/-- **(T1)** `Symmetries` for all signs. -/
def SignedSymmetries : Prop := ∀ (N : ℕ+) (s : Fin 4 → Bool) (U : GaugeField N), star (signedMoved s U) = signedMoved s U ∧
  (onSpin chargeConj * (onSpin gammaFive * signedMoved s U))ᵀ = -(onSpin chargeConj * (onSpin gammaFive * signedMoved s U))
/-- **(T2)** `SeamMove` for all signs, for the observable `1`. -/
def SignedSeamMove : Prop := ∀ (N : ℕ+) (u m : ℝ) (s : Fin 4 → Bool) (U : GaugeField N), Even N.val →
  (signedWeight u s U : ℂ) * berezin (gaussian (onSpin chargeConj * signedOperator u m s U)) =
    berezin (gaussian (m • onSpin chargeConj) * heatState (onSpin chargeConj) (onSpin gammaFive) (signedMoved s U) u)
/-- **(T3)** `HeatSplit` for all signs of the axes 0, 1, 2, and with an index `σ i` in each half: the axis 3 is antiperiodic where `σ i = σ j`, and periodic where `σ i ≠ σ j`. -/
def SignedHeatSplit : Prop :=
  ∀ (N : ℕ+) (θ : Grassmann N → Grassmann N) (s : Fin 4 → Bool) (k : ℕ) (σ : Fin k → Bool) (U : Fin k → Fin k → GaugeField (N*2)) (x : Fin k → GaugeField (N*2)), Even N.val → IsMirror θ → Glued U x →
    SplitBy θ (halfSites N) fun i j => heat (onSpin chargeConj) (onSpin gammaFive * signedMoved (Function.update s 3 (σ i == σ j)) (fermionLinks (U i j)))
/-- **(T4)** `TameIntegrand` for all signs, for the observable `1`. -/
def SignedTame : Prop := ∀ (N : ℕ+) (u m : ℝ) (s : Fin 4 → Bool), Measurable (signedIntegrand (N:=N) u m s) ∧ ∃ K, ∀ U, ‖signedIntegrand (N:=N) u m s U‖ ≤ K

/-! ## The nodes for the links -/

/-- **(T5) The integral over the links with two signs.** `HaarGram` for functions `f true`, `f false` that form one positive matrix with the index `σ`. With flux the weight is `K(B) h(p,B) h(p',-B)` in place of `K(B) h(p,B) h(p',B)`. -/
def HaarTwist : Prop :=
  ∀ (N : ℕ+) (b : Bool) (β : ℝ) (c : SU2 → ℝ) (f : Bool → GaugeField (N*2) → ℂ), IsCutoff c → (∀ t, Measurable (f t)) → (∀ t, ∃ K, ∀ U, ‖f t U‖ ≤ K) → (∀ t U, f t (flipLinks U) = f t U) →
    (∀ (k : ℕ) (σ : Fin k → Bool) (U : Fin k → Fin k → GaugeField (N*2)) (x : Fin k → GaugeField (N*2)) (a : Fin k → ℝ), Glued U x →
      ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ j, (a i * a j : ℂ) * f (σ i == σ j) (U i j) = r) →
        |(∫ U, (boxWeight b β c U : ℂ) * f false U ∂gaugeMeasure (N*2)).re| ≤ (∫ U, (wilsonWeight β c U : ℂ) * f true U ∂gaugeMeasure (N*2)).re

/-! ## The exchange of two axes -/

/-- **(T6)** Without flux, for all signs. -/
def SwapSigned : Prop := ∀ (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (u m : ℝ) (s : Fin 4 → Bool) (i j : Fin 4), IsCutoff c → signedIntegral N false β c u m (s ∘ Equiv.swap i j) = signedIntegral N false β c u m s
/-- **(T7)** With the flux, for the periodic gluino, axes 0 and 3. -/
def SwapFlux : Prop := ∀ (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (u m : ℝ), IsCutoff c → twistedAuxIntegral N β c u m = signedIntegral N true β c u m fun _ => false

/-! ## The composition -/

/-- The statement on one fibre; the constant is that of `massIntegral`. -/
def SignedFibre : Prop :=
  ∀ (N : ℕ+), Even N.val → ∀ (u m : ℝ) (s : Fin 4 → Bool), 0 ≤ u → ∀ (k : ℕ) (σ : Fin k → Bool) (U : Fin k → Fin k → GaugeField (N*2)) (x : Fin k → GaugeField (N*2)) (a : Fin k → ℝ), Glued U x →
    ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ j, (a i * a j : ℂ) * (signedIntegrand u m (Function.update s 3 (σ i == σ j)) (U i j) / massIntegral N) = r

end
end TargetReconstruction.Step05
