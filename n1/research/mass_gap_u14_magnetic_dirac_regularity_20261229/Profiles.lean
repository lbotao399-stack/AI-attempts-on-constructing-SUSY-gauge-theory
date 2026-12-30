import Regularity.Projection
import Regularity.Diagonal
import Regularity.Measurement
import Regularity.PairBound

/-!
# Strict ordered responses to arbitrary positive continuous profiles
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {s : Selection} {x y : CellSpace}

variable {h k : C(UnitBox,ℝ)}

def active (h : C(UnitBox,ℝ)) : Prop := (∀ z, 0 ≤ h z) ∧ ∃ z, 0 < h z

theorem active_iff (h : C(UnitBox,ℝ)) : active h ↔ (∀ z, 0 ≤ h z) ∧ h ≠ 0 := by
  refine ⟨fun a => ⟨a.1,?_⟩,fun a => ⟨a.1,?_⟩⟩
  · obtain ⟨z,p⟩ := a.2
    intro e
    rw [e] at p
    exact lt_irrefl _ p
  by_contra! t
  exact a.2 (ContinuousMap.ext (fun z => (t z).antisymm (a.1 z)))

theorem profile_positive (p : active h) (a : x ∈ continuumSpace s) (m : x ≠ 0) :
    0 < (cellCoeff h x x).re := by
  rw [projection_weak] at a
  refine positive_diagonal (f:=fun z => h (boxClip z)) a m
    (h.continuous.comp clip_continuous) (fun z => p.1 _) ?_ (product_ae h x)
  obtain ⟨z,b⟩ := p.2
  exact ⟨z,z.property,by change 0 < h (boxClip z);rw [clip_fixes];exact b⟩

theorem profile_lower (s : Selection) (p : active h) :
    ∃ r : ℝ, 0 < r ∧ lowerForm (continuumSpace s) (multiplier h) r := by
  letI := (continuum_four s).1
  exact uniform_positive _ _ (multiplier_cont h) (fun _ a m => profile_positive p a m)

theorem cell_entry (h : C(UnitBox,ℝ)) (x y : CellSpace) :
    cellCoeff h x y = ⟪x,multiplier h y⟫_ℂ := rfl

theorem cell_formula (h k : C(UnitBox,ℝ)) (x y : CellSpace) :
    continuumPair h k x y = ordered (multiplier h) (multiplier k) cellPartner x y := by
  simp only [continuumPair,cell_entry,ordered]

theorem frame_lower (l : FixedLines s x y) {r t : ℝ} (u : 0 < r) (v : 0 < t)
    (b : lowerForm (continuumSpace s) (multiplier h) r)
    (d : lowerForm (continuumSpace s) (multiplier k) t) :
    ∃ w : ℝ, 2*r*t ≤ w ∧ continuumPair h k x y = w := by
  rw [cell_formula]
  exact ordered_floor (product_real h) (product_real k) (original_partner s) (paired_frame l) u v b d

theorem continuum_value (s : Selection) (p : active h) (q : active k) :
    ∃ w : ℝ, 0 < w ∧ ∀ x y, FixedLines s x y → continuumPair h k x y = w := by
  obtain ⟨r,hr,b⟩ := profile_lower s p
  obtain ⟨t,ht,d⟩ := profile_lower s q
  obtain ⟨x,y,l⟩ := lines_exist s
  obtain ⟨w,hw,e⟩ := frame_lower l hr ht b d
  exact ⟨w,lt_of_lt_of_le (by positivity) hw,fun _ _ l' =>
    (continuum_independent l' l _ _).trans e⟩

#print axioms XuGap.MagneticGrid.Regularity.active
#print axioms XuGap.MagneticGrid.Regularity.active_iff
#print axioms XuGap.MagneticGrid.Regularity.profile_positive
#print axioms XuGap.MagneticGrid.Regularity.profile_lower
#print axioms XuGap.MagneticGrid.Regularity.cell_entry
#print axioms XuGap.MagneticGrid.Regularity.cell_formula
#print axioms XuGap.MagneticGrid.Regularity.frame_lower
#print axioms XuGap.MagneticGrid.Regularity.continuum_value

end XuGap.MagneticGrid.Regularity
