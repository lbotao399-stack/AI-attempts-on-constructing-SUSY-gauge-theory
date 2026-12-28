import XuGap.ActualPointTimeBlocks
import XuGap.UnitBlocks
import XuGap.EnergyBlocks
noncomputable section
open MeasureTheory Filter Topology Real
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H)
def actualUnitFlow (j:ℕ):H→L[ℂ]H:= (1/2:ℂ) • S.read (actualWindowEnergyCap (1/2) (2*j))
omit [CompleteSpace H] in
theorem actualUnitFlow_unit (j:ℕ):UnitInterval (actualUnitFlow S j) j:=by
  unfold UnitInterval actualUnitFlow
  rw [←S.scale _ (actualWindowEnergyCap_bounded _ _),←S.constant,←S.sub
    (BoundedSymbol.scale (1/2:ℂ) (actualWindowEnergyCap_bounded _ _))
    (show BoundedSymbol (fun _ : FourMomentum => (↑((j:ℝ)+1/2):ℂ)) from
      ⟨measurable_const,‖(↑((j:ℝ)+1/2):ℂ)‖,fun _=>le_rfl⟩)]
  apply S.cost ((BoundedSymbol.scale (1/2:ℂ) (actualWindowEnergyCap_bounded _ _)).diff
    ⟨measurable_const,‖(↑((j:ℝ)+1/2):ℂ)‖,fun _=>le_rfl⟩)
  intro p
  unfold actualWindowEnergyCap
  push_cast
  rw [show (1/2:ℂ)*↑(max ((2:ℝ)*j) (min ((2:ℝ)*j+2) ((1/2:ℝ)⁻¹*p.1)))-
      ((j:ℂ)+1/2)=↑((1/2:ℝ)*(max ((2:ℝ)*j) (min ((2:ℝ)*j+2) ((1/2:ℝ)⁻¹*p.1)))-((j:ℝ)+1/2)) by push_cast;ring,
      Complex.norm_real,Real.norm_eq_abs,abs_le]
  have hl:=le_max_left ((2:ℝ)*j) (min ((2:ℝ)*j+2) ((1/2:ℝ)⁻¹*p.1))
  have hu:=max_le (show (2:ℝ)*j≤(2:ℝ)*j+2 by linarith) (min_le_left ((2:ℝ)*j+2) ((1/2:ℝ)⁻¹*p.1))
  constructor <;> linarith
variable (F:PointForm S.resolution.pieces) (y:Spatial)
def actualUnitPointBlock (j k:ℕ) (t:ℝ):H→L[ℂ]H:=
  actualPointTimeIntegrand F y j k ((1/2:ℝ)*t)
theorem actualUnitPointBlock_cont (j k:ℕ):Continuous (actualUnitPointBlock S F y j k):=by
  unfold actualUnitPointBlock actualPointTimeIntegrand
  have hc:Continuous (fun t:ℝ=>((1/2:ℝ)*t) • axis 0):=(continuous_const.mul continuous_id).smul continuous_const
  exact (((actualWindowWave_cont S (1/2) (by norm_num) (2*j)).comp hc).mul continuous_const).mul
    ((actualWindowWave_cont S (1/2) (by norm_num) (2*k)).comp hc.neg)
theorem actualUnitPointBlock_derivative (j k:ℕ) (t:ℝ):
    HasLineDerivAt ℝ (actualUnitPointBlock S F y j k)
      (timeAction 1 (actualUnitFlow S j) (actualUnitFlow S k) (actualUnitPointBlock S F y j k t)) t 1:=by
  let D:=physicalPoint F (2+(j:ℝ)+k) (spaceVector y)
  have h:=((actualWindowWave_direction S (1/2) (by norm_num) (2*j) (((1/2:ℝ)*t) • axis 0)).smul (1/2:ℝ)).mul_const D
  have h':=((actualWindowWave_direction_negative S (1/2) (by norm_num) (2*k) (((1/2:ℝ)*t) • axis 0)).smul (1/2:ℝ))
  unfold HasLineDerivAt at h h' ⊢
  have hh:=h.mul h'
  simp only [zero_smul,add_zero] at hh ⊢
  have he (s:ℝ):((1/2:ℝ)*t) • axis 0+s • ((1/2:ℝ) • axis 0)=((1/2:ℝ)*(t+s)) • axis 0:=by rw [smul_smul,←add_smul];congr 1;ring
  simp_rw [he] at hh
  convert hh using 1
  · funext z
    unfold actualUnitPointBlock actualPointTimeIntegrand D
    rw [smul_eq_mul,mul_one]
  · change (Complex.I * ((1:ℝ):ℂ)) • ((actualUnitFlow S j) * (actualUnitPointBlock S F y j k t) -
      (actualUnitPointBlock S F y j k t) * (actualUnitFlow S k)) = _
    unfold actualUnitPointBlock actualPointTimeIntegrand actualUnitFlow D
    have hc : ((↑(1/2:ℝ)):ℂ) = (1/2:ℂ):=by norm_num
    simp only [Complex.ofReal_one,mul_one,←Complex.coe_smul,hc,smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc,smul_sub]
    simp only [mul_comm Complex.I (1/2:ℂ),mul_neg,neg_smul,sub_eq_add_neg]
#print axioms XuGap.actualUnitFlow
#print axioms XuGap.actualUnitFlow_unit
#print axioms XuGap.actualUnitPointBlock
#print axioms XuGap.actualUnitPointBlock_cont
#print axioms XuGap.actualUnitPointBlock_derivative
end XuGap
