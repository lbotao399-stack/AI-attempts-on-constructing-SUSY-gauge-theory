import Regularity.DiracTest
import Regularity.Descent

/-!
# The weak equation against smooth magnetic tests in the physical cell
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
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure unitMeasure := unitMeasure_probability


open Finset

structure Weak (ε : ℝ) (X : Vec → Fiber) : Prop where
  mem : MemLp X 2 unitMeasure
  annihilate : ∀ v, Test v → (∫ x, ⟪X x,D ε v x⟫_ℂ ∂unitMeasure) = 0

def pairing (X v : Vec → Fiber) (x : Vec) := ⟪X x,v x⟫_ℂ

theorem ae_cell : ∀ᵐ x ∂unitMeasure, x ∈ unitCell :=
  ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

theorem in_box {x : Vec} (h : x ∈ unitCell) : x ∈ Set.Icc (0:Vec) 1 :=
  ⟨fun i => (h i (Set.mem_univ _)).1,fun i => (h i (Set.mem_univ _)).2.le⟩

variable {ε : ℝ} {X v : Vec → Fiber}

theorem Weak.paired (h : Weak ε X) (p : Test v) :
    MemLp (pairing X v) 2 unitMeasure := by
  obtain ⟨c,b⟩ := (isCompact_Icc (a:=(0:Vec)) (b:=1)).exists_bound_of_continuousOn
    p.smooth.continuous.continuousOn
  refine (h.mem.norm.const_mul c).mono'
    (h.mem.1.inner p.smooth.continuous.aestronglyMeasurable) ?_
  filter_upwards [ae_cell] with x hx
  rw [mul_comm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (b x (in_box hx)) (norm_nonneg _))

theorem mode_le (k : Shift) (x : Vec) : ‖mode k x‖ ≤ 1 :=
  ((mFourier k).norm_coe_le_norm (wrap x)).trans_eq mFourier_norm

theorem Weak.integrand (h : Weak ε X) (p : Test v) (k : Shift) :
    Integrable (fun x => mode (-k) x * pairing X v x) unitMeasure :=
  ((h.paired p).integrable (by norm_num)).bdd_mul
    (mode_smooth _).continuous.aestronglyMeasurable ⟨1,mode_le _⟩

theorem Weak.bound (h : Weak ε X) (p : Test v) (k : Shift) :
    ‖coeff (pairing X v) k‖ ≤ ∫ x, ‖pairing X v x‖ ∂unitMeasure := by
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (h.integrand p k).norm ((h.paired p).integrable (by norm_num)).norm ?_)
  intro x
  simp only [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mode_le _ _)

theorem Weak.row (h : Weak ε X) (p : Test v) (k : Shift) :
    coeff (pairing X (D ε v)) k =
      2*(Real.pi:ℂ)*Complex.I * ∑ i, (k i:ℂ) *
        coeff (pairing X (fun x => G i (v x))) k := by
  have a := h.annihilate _ (p.modulated (-k))
  simp only [modulated_D p,inner_sub_right,inner_sum,inner_smul_right] at a
  have b (i : Fin 4) (_ : i ∈ univ) :=
    (h.integrand (p.cliff i) k).const_mul (2*(Real.pi:ℂ)*Complex.I*(k i:ℂ))
  have c := h.integrand (p.dirac ε) k
  unfold pairing at b c
  rw [integral_sub c (integrable_finset_sum _ b),
    integral_finset_sum _ b] at a
  refine (sub_eq_zero.mp a).trans ?_
  simp only [integral_const_mul,mul_assoc,coeff,pairing,mul_sum]

#print axioms XuGap.MagneticGrid.Regularity.Weak
#print axioms XuGap.MagneticGrid.Regularity.pairing
#print axioms XuGap.MagneticGrid.Regularity.ae_cell
#print axioms XuGap.MagneticGrid.Regularity.in_box
#print axioms XuGap.MagneticGrid.Regularity.Weak.paired
#print axioms XuGap.MagneticGrid.Regularity.mode_le
#print axioms XuGap.MagneticGrid.Regularity.Weak.integrand
#print axioms XuGap.MagneticGrid.Regularity.Weak.bound
#print axioms XuGap.MagneticGrid.Regularity.Weak.row

end XuGap.MagneticGrid.Regularity
