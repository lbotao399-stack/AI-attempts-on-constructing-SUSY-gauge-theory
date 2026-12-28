import XuGap.SmoothedColumn
import XuGap.SmoothDomain

/-!
# Assembling a time field from its interval matrices

The resolution requirement in TimeField is proved from the block
motion. No continuity of an uncompressed point operator is needed.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {m : ℕ} {C : ℝ} {R : UnitResolution H}

structure IntervalTable (R : UnitResolution H) (m : ℕ) (C : ℝ) where
  nonneg : 0 ≤ C
  flow : ℕ → H →L[ℂ] H
  unit : ∀ j, UnitInterval (flow j) j
  block : ℕ → ℕ → ℝ → H →L[ℂ] H
  cont : ∀ j k, Continuous (block j k)
  point : ∀ j k t, ‖block j k t‖ ≤ C * (1+(j:ℝ)+k)^m
  derivative : ∀ j k t, HasLineDerivAt ℝ (block j k)
    (timeAction 1 (flow j) (flow k) (block j k t)) t 1
  left : ∀ j k t, R.band j * block j k t = block j k t

variable (A : IntervalTable R m C)

def IntervalTable.entry (f : TimeTest) (j k : ℕ) : H →L[ℂ] H :=
  ∫ t, f t • A.block j k t

theorem IntervalTable.integrable (f : TimeTest) (j k : ℕ) :
    Integrable (fun t => f t • A.block j k t) :=
  smear_integrable volume f (A.cont j k) (A.point j k)

theorem IntervalTable.entry_add (f g : TimeTest) (j k : ℕ) :
    A.entry (f+g) j k = A.entry f j k + A.entry g j k := by
  simp only [IntervalTable.entry,SchwartzMap.add_apply,add_smul]
  exact integral_add (A.integrable f j k) (A.integrable g j k)

theorem IntervalTable.entry_smul (c : ℂ) (f : TimeTest) (j k : ℕ) :
    A.entry (c • f) j k = c • A.entry f j k := by
  simp only [IntervalTable.entry,SchwartzMap.smul_apply,smul_assoc,integral_smul]

variable [CompleteSpace H]

theorem IntervalTable.left_entry (f : TimeTest) (j k : ℕ) :
    R.band j * A.entry f j k = A.entry f j k := by
  let L := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (R.band j)
  change L (∫ t, f t • A.block j k t) = _
  rw [← L.integral_comp_comm (A.integrable _ _ _)]
  simp only [map_smul]
  change (∫ t, f t • (R.band j * A.block j k t)) = _
  simp only [A.left,IntervalTable.entry]

def tableCost (r m : ℕ) (C : ℝ) (f : TimeTest) :=
  2^(r+m) * (3^(r+m+2) * weightIntegral (volume : Measure ℝ) * C) *
    blockTest volume (1:ℝ) (r+m+2) f

theorem tableCost_nonneg (r m : ℕ) (hc : 0 ≤ C) (f : TimeTest) :
    0 ≤ tableCost r m C f :=
  mul_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (by positivity) (weightIntegral_nonneg _)) hc)) (apply_nonneg _ _)

variable {D : Type*} [AddCommGroup D] [Module ℂ D] (E : EnergyPieces D H)

theorem IntervalTable.cell_bound (f : TimeTest) (u : D) (r j k : ℕ) :
    (1+(j:ℝ))^r * ‖A.entry f j k (E.piece k u)‖ ≤
      (tableCost r m C f * E.p (r+m+2) u) * (1/(1+(k:ℝ))^2) :=
  unit_energy_term (E := E)
    (mul_nonneg (mul_nonneg (by positivity) (weightIntegral_nonneg _)) A.nonneg)
    (apply_nonneg _ _) (unit_smear volume f _ _ (A.unit j) (A.unit k)
      (A.cont j k) (A.point j k) (A.derivative j k)) u

#print axioms XuGap.IntervalTable.integrable
#print axioms XuGap.IntervalTable.entry_add
#print axioms XuGap.IntervalTable.entry_smul
#print axioms XuGap.IntervalTable.left_entry
#print axioms XuGap.tableCost_nonneg
#print axioms XuGap.IntervalTable.cell_bound

end XuGap
