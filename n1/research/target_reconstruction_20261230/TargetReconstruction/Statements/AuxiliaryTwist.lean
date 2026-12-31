import TargetReconstruction.Statements.Auxiliary
import TargetReconstruction.Statements.EnergyFamily

/-!
# The clause `twist` from a finite inequality and an estimate

The clause `twist` of `Energy.Schedules.Estimates` compares the partition functions of the ensembles A and P: `Z_P ≤ Z_A` up to a number that tends to zero with the cutoff, in each fixed box. The paper gets it in two parts.

* `AuxiliaryTwist` is **closed**, a statement about finitely many integrals: for the auxiliary integral of Step 5 (`auxIntegral`, observable `1`) the inequality `|Z_P| ≤ Z_A` is exact on every even lattice. It is not proved here.
* `TwistCompared` is an **estimate**, not proved: after the common factors, `Z_A` and `Z_P` differ from the auxiliary integrals with the same data by numbers that tend to zero.

`TwistFromTwo` joins them. It is elementary.

**Why `AuxiliaryTwist` holds.** P differs from A in the sign of the gluino at the seam on each of the four axes, and in the sign `-1` at one corner of each (1,2) plane. Change one axis after the other, first axis 1. Reflect that axis in two planes that contain links but no gluino site; this needs `N` even. A two-link of the gluino never lies in such a plane, so the gluino does not depend on the links in the planes, and it crosses each plane by a sum of terms `Θ(V)V`. Hence the integral is `⟨K, K⟩` for A on this axis, and `⟨K, T K⟩` after the change, where `T` is unitary: the sign of the spin is `-1` for each crossing at one plane, and the flux is moved into the plane by the sign `-1` of the links `(x, 2)` with `x₁ = x₂ = 0`, which leaves the plaquettes in the plane as they are. By Cauchy-Schwarz each change can only decrease the absolute value. The flux goes with axis 1; on the axes 2, 3, 4 only the spin sign changes. No sign of `β` or of the mass is used.

**Sources.** Vacuum energy note §2, Lemma 2: (5) is `AuxiliaryTwist`, (7a) is the second half of `TwistCompared`, and its first half is (1) of the gram division note. For the lattice of `Paper.Target`: `actual-AP-twist-heat-and-volume.md` (packet 160) and `actual-magnetic-hard-two-center-cochain.md`. For the older lattice the finite inequality is proved in Lean 4.19 (#2089), and #2666 has the comparison with a coupling of the auxiliary pair that is fitted separately.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper Set
open scoped Topology ComplexOrder
noncomputable section

/-! ## The auxiliary integral in the ensembles A and P -/

section Auxiliary
variable {N : ℕ+}

/-- As `hermitianWilson`, for the periodic gluino. -/
def periodicHermitian (U : GaugeField N) : FieldOp N := onSpin gammaFive * periodicWilson U

open scoped Matrix.Norms.L2Operator in
/-- As `auxOperator`, for the periodic gluino. -/
def periodicAuxOperator (u m : ℝ) (U : GaugeField N) : FieldOp N :=
  (m : ℂ) • 1 + (1/2 : ℝ) • (1 + onSpin gammaFive * cfc (fun h : ℝ => Real.tanh (u * h / 2)) (periodicHermitian U))

open scoped Matrix.Norms.L2Operator in
/-- As `auxWeight`, for the periodic gluino. -/
def periodicAuxWeight (u : ℝ) (U : GaugeField N) : ℝ :=
  Real.exp ((trace (cfc (fun h : ℝ => Real.log (Real.cosh (u * h / 2))) (periodicHermitian U))).re / 2)

/-- The auxiliary integral in P, not normalized: `auxIntegral` for the observable `1`, with the flux of `twistedWeight` and the periodic gluino of `twistedIntegral`. -/
def twistedAuxIntegral (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (u m : ℝ) : ℂ :=
  ∫ U : GaugeField (N*2), ((twistedWeight β c U * periodicAuxWeight u (fermionLinks U) : ℝ) : ℂ) *
    berezin (gaussian (onSpin chargeConj * periodicAuxOperator u m (fermionLinks U))) ∂gaugeMeasure (N*2)

end Auxiliary

/-- The auxiliary partition function in A, with the constant of `partitionA`. -/
def auxiliaryA (N : ℕ+) (c : SU2 → ℝ) (β u m : ℝ) : ℝ := (auxIntegral (N := N) β c u m (fun _ => 1) / massIntegral N).re

/-- The auxiliary partition function in P, with the constant of `partitionP`. -/
def auxiliaryP (N : ℕ+) (c : SU2 → ℝ) (β u m : ℝ) : ℝ := (twistedAuxIntegral N β c u m / massIntegral N).re

/-- **Closed, not proved here.** The twist can only decrease the auxiliary partition function. In particular `0 ≤ auxiliaryA`. The sign of `auxiliaryP` is not claimed. -/
def AuxiliaryTwist : Prop :=
  ∀ (N : ℕ+) (c : SU2 → ℝ) (β u m : ℝ), Even N.val → IsCutoff c → 0 ≤ u → |auxiliaryP N c β u m| ≤ auxiliaryA N c β u m

/-! ## The estimate -/

namespace Energy

/-- The numbers of the auxiliary pair, in each schedule `l`, box `i`, depth `N` and at each coupling `δ`. In the notes they are those of the comparison trajectory of A. They are the same for A and for P. -/
structure AuxNumbers where
  /-- the coupling -/
  b : ℕ → ℕ → ℕ → ℝ → ℝ
  /-- the time of the heat operator -/
  heat : ℕ → ℕ → ℕ → ℝ → ℝ
  /-- the additive mass -/
  mass : ℕ → ℕ → ℕ → ℝ → ℝ
  /-- the total scalar -/
  scalar : ℕ → ℕ → ℕ → ℝ → ℝ
  heat_nonneg : ∀ l i N δ, 0 ≤ heat l i N δ

/-- **The estimate, NOT proved.** In each schedule, box and coupling, the physical and the auxiliary partition function have the same limit behaviour in A, and also in P: the differences, each with its scalar, tend to zero with the cutoff. No rate and no uniformity in `l`, `i`, `δ` is asked. -/
def TwistCompared (P : Schedules) (A : AuxNumbers) : Prop :=
  ∀ l i, ∀ δ ∈ Icc P.lo P.hi,
    Tendsto (fun N => Real.exp (-P.u l i N δ) * partitionA (P.n l i N) P.c (P.b l i N δ).re -
      Real.exp (-A.scalar l i N δ) * auxiliaryA (P.n l i N) P.c (A.b l i N δ) (A.heat l i N δ) (A.mass l i N δ)) atTop (𝓝 0) ∧
    Tendsto (fun N => Real.exp (-P.u l i N δ) * partitionP (P.n l i N) P.c (P.b l i N δ).re -
      Real.exp (-A.scalar l i N δ) * auxiliaryP (P.n l i N) P.c (A.b l i N δ) (A.heat l i N δ) (A.mass l i N δ)) atTop (𝓝 0)

/-- **Closed, elementary.** The two parts give the clause `twist` of `Schedules.Estimates`, for every schedule `l`. `even` is the clause of `FamilyInputs`, for the schedule `0` only; `Schedules.same` carries it to the others. -/
def TwistFromTwo : Prop :=
  AuxiliaryTwist → ∀ (P : Schedules) (A : AuxNumbers), (∀ i, ∀ᶠ N in atTop, Even (P.n 0 i N).val) → TwistCompared P A →
    ∀ l i, ∀ δ ∈ Icc P.lo P.hi, ∀ ε > 0, ∀ᶠ N in atTop, (P.FP l i N δ).re ≤ (P.F l i N δ).re + ε

end Energy
end
end TargetReconstruction
