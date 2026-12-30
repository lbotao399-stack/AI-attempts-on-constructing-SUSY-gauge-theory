import Regularity.UniformProfile

/-!
# Simultaneous lower bounds independent of the magnetic selection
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

variable {h k : C(UnitBox,ℝ)} {R : ℝ}

def gridLower (s : Selection) (h k : C(UnitBox,ℝ)) (R : ℝ) : Prop :=
  ∀ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    ∀ K, ready s B n K → ∀ A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4),
    ∀ d : Band A B, ∀ u v, PairedRead d.F u v →
      ∃ b : ℝ, R < b ∧ modeRead h k u v = b

def commonLower (h k : C(UnitBox,ℝ)) (R : ℝ) : Prop :=
  0 < R ∧ ∀ s : Selection,
    (∃ v : ℝ, 2*R ≤ v ∧ ∀ x y, FixedLines s x y → continuumPair h k x y = v) ∧
    gridLower s h k R

theorem sufficient_lower (a : 0 < R)
    (f : ∀ s x y, FixedLines s x y → ∃ v : ℝ, 2*R ≤ v ∧ continuumPair h k x y = v) :
    commonLower h k R := by
  refine ⟨a,fun s => ?_⟩
  obtain ⟨x,y,l⟩ := lines_exist s
  obtain ⟨v,t,e⟩ := f s x y l
  exact ⟨⟨v,t,fun _ _ j => (continuum_independent j l _ _).trans e⟩,
    fun B => transfer_floor l h k e (by linarith) B⟩

theorem power_pair : ∃ α : ℝ, ∃ M : ℕ, 0 < α ∧ 0 < M ∧
    ∀ (h k : C(UnitBox,ℝ)) (r t z w : ℝ), diskProfile h r z → diskProfile k t w →
      commonLower h k (α*r*t*(z*w)^M) := by
  obtain ⟨C,L,N,e⟩ := parameters_exist
  have i := coefficient_pos L N
  refine ⟨(coefficient L N)^2,4*N,by positivity,Nat.mul_pos (by decide) e.lower,?_⟩
  intro h k r t z w p q
  have a : 0 < r := p.height
  have b : 0 < t := q.height
  have c : 0 < z := p.scale
  have d : 0 < w := q.scale
  exact sufficient_lower (by positivity) (fun _ _ _ l => e.frame_floor p q l)

theorem simultaneous_lower (p : active h) (q : active k) : ∃ R, commonLower h k R := by
  obtain ⟨_,_,_,_,f⟩ := power_pair
  obtain ⟨r,z,b⟩ := active_disk p
  obtain ⟨t,w,d⟩ := active_disk q
  exact ⟨_,f h k r t z w b d⟩

#print axioms XuGap.MagneticGrid.Regularity.gridLower
#print axioms XuGap.MagneticGrid.Regularity.commonLower
#print axioms XuGap.MagneticGrid.Regularity.sufficient_lower
#print axioms XuGap.MagneticGrid.Regularity.power_pair
#print axioms XuGap.MagneticGrid.Regularity.simultaneous_lower

end XuGap.MagneticGrid.Regularity
