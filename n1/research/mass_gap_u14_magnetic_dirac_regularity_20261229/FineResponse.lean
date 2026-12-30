import Regularity.Profiles

/-!
# Uniform transfer over whole fine patches and every paired frame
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

theorem read_real {n : ℕ} [NeZero n] (h k : C(UnitBox,ℝ)) (u v : Fields n) :
    ∃ b : ℝ, modeRead h k u v = b :=
  ⟨_,slotPair_eq physicalJ physicalJ_anti physicalJ_square
    (sampleBox n h) (sampleBox n k) (asSite u) (asSite v)⟩

theorem transfer_floor (l : FixedLines s x y) (h k : C(UnitBox,ℝ)) {w r : ℝ}
    (e : continuumPair h k x y = w) (a : r < w) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    ∀ K, ready s B n K → ∀ A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4),
    ∀ d : Band A B, ∀ u v, PairedRead d.F u v →
      ∃ b : ℝ, r < b ∧ modeRead h k u v = b := by
  filter_upwards [uniform_reading l B h k (sub_pos.mpr a)] with n t
  intro _ K g A q d u v f
  obtain ⟨b,c⟩ := read_real h k u v
  refine ⟨b,?_,c⟩
  have z := t K g A q d u v f
  rw [e,c,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt] at z
  linarith only [z.1]

theorem positive_all_frames (s : Selection) (p : active h) (q : active k) :
    ∃ r : ℝ, 0 < r ∧
      (∀ x y, FixedLines s x y → continuumPair h k x y = ((2*r:ℝ):ℂ)) ∧
      ∀ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∀ K, ready s B n K → ∀ A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4),
      ∀ d : Band A B, ∀ u v, PairedRead d.F u v →
        ∃ b : ℝ, r < b ∧ modeRead h k u v = b := by
  obtain ⟨w,a,e⟩ := continuum_value s p q
  obtain ⟨x,y,l⟩ := lines_exist s
  refine ⟨w/2,half_pos a,fun x y t => ?_,fun B =>
    transfer_floor l h k (e x y l) (half_lt_self a) B⟩
  rw [e x y t,two_mul,add_halves]

#print axioms XuGap.MagneticGrid.Regularity.read_real
#print axioms XuGap.MagneticGrid.Regularity.transfer_floor
#print axioms XuGap.MagneticGrid.Regularity.positive_all_frames

end XuGap.MagneticGrid.Regularity
