import TargetCenteredSusceptibility.Bilinears

/-! The affine mass line on the blocked gauge field and the original massless denominator. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassTarget
open Paper Matrix MeasureTheory Polynomial
open scoped BigOperators
noncomputable section
variable {N : ℕ+}

/-- The four-antiperiodic overlap at the prescribed seam. -/
def actualD (U : GaugeField (N*2)) : FieldOp N :=
  overlap (fun _ => ((N.val/2 : ℕ) : ZMod N.val)) (fermionLinks U)

def centeredD (D : FieldOp N) (m : ℂ) : FieldOp N :=
  m • 1 + (1-m) • D

/-- The affine identity connecting the two mass parameters. -/
theorem additive_matrix (D : FieldOp N) (t : ℂ) (ht : 1+t ≠ 0) :
    D + t • 1 = (1+t) • centeredD D (t/(1+t)) := by
  unfold centeredD
  rw [smul_add, smul_smul, smul_smul]
  have h1 : (1+t)*(t/(1+t))=t := by field_simp [ht]
  have h2 : (1+t)*(1-t/(1+t))=1 := by field_simp [ht]; ring
  rw [h1,h2,one_smul,add_comm]

/-- Homogeneity from the finite Pfaffian pairing formula. -/
theorem nativePf_scale {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] (e : ι × Bool ≃ n)
    (A : Matrix n n ℂ) (t : ℂ) :
    pfaffian e (t • A)=t^(Fintype.card ι)*pfaffian e A := by
  unfold pfaffian
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem nativeAdditivePf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι × Bool ≃ Component N) (U : GaugeField (N*2))
    (t : ℂ) (ht : 1+t ≠ 0) :
    pfaffian e (onSpin chargeConj * (actualD U + t • 1)) =
      (1+t)^(Fintype.card ι) *
        pfaffian e (onSpin chargeConj * centeredD (actualD U) (t/(1+t))) := by
  rw [additive_matrix (actualD U) t ht, Matrix.mul_smul, nativePf_scale]

/-- The original massless lattice integral on the doubled gauge lattice. -/
def vacuumZ (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : ℂ :=
  latticeIntegral (N:=N) β c (fun _ => 1)

/-- The auxiliary centered mass variable leaves the bare coupling and cutoff fixed. -/
def actualCenterPartition (N : ℕ+) (β : ℝ) (c : SU2 → ℝ)
    (m : ℂ) : ℂ :=
  (∫ U : GaugeField (N*2), (wilsonWeight β c U : ℂ) *
    berezin (gaussian (onSpin chargeConj * centeredD (actualD U) m))
        ∂gaugeMeasure (N*2)) / vacuumZ N β c

def quad (A : FieldOp N) : Grassmann N :=
  (1/2 : ℂ) • ∑ p, ∑ q, A p q • (gluino p * gluino q)

/-- The quadratic coefficient in the direction C(1-D). Its identification after gauge integration uses the finite Gaussian expansion. -/
def actualCenterSecond (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : ℂ :=
  latticeIntegral (N:=N) β c (fun U =>
    (1/2 : ℂ) • (quad (onSpin chargeConj * (1-actualD U)))^2) /
    vacuumZ N β c

/-- Second moment divided by two for the two original bilinears. -/
def actualShiftSecond (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : ℂ :=
  latticeIntegral (N:=N) β c (fun U => (1/2 : ℂ) • (shiftedMark U)^2) /
    vacuumZ N β c

/-- Density of an insertion independent of the gauge links. -/
def nativeDensity (β : ℝ) (c : SU2 → ℝ) (A : Grassmann N)
    (U : GaugeField (N*2)) : ℂ :=
  (wilsonWeight β c U : ℂ) *
    berezin (gaussian (onSpin chargeConj * actualD U) * A)

def rawAddFirst (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : ℂ :=
  latticeIntegral (N:=N) β c (fun _ => bareAddMark N) / vacuumZ N β c

def rawAddSecond (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : ℂ :=
  latticeIntegral (N:=N) β c (fun _ => (1/2 : ℂ) • (bareAddMark N)^2) /
    vacuumZ N β c

end
end DoubledMassTarget
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassTarget.actualD
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.centeredD
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.additive_matrix
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.nativePf_scale
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.nativeAdditivePf
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.vacuumZ
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.actualCenterPartition
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.quad
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.actualCenterSecond
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.actualShiftSecond
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.nativeDensity
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.rawAddFirst
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.rawAddSecond
