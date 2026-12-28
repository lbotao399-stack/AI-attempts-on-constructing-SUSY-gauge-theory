import XuGap.NativeMagneticGridReassemble947
import XuGap.NativeGridSmoothSampling947
import XuGap.NativeGridPeriodicLp947
import XuGap.NativeGridTranslation947
namespace XuGap.NativeMagneticGridReassembleEnergy947
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped BigOperators Matrix
open XuGap.NativeGridCells947 XuGap.NativeGridStep947 XuGap.NativeGridShift947 XuGap.NativeGridPeriodicLp947
open XuGap.NativeGridMollifier947 XuGap.NativeGridMollifierError947 XuGap.NativeGridTranslation947 XuGap.NativeGridSmoothSampling947
open XuGap.NativeChartProduct947 XuGap.NativeChartPartition947 XuGap.NativeMagneticChartCoeff947 XuGap.NativeMagneticGridReassemble947
open XuGap.MagneticSpin947

local instance : MeasurableSpace Spin := borel Spin
local instance : BorelSpace Spin := ⟨rfl⟩

theorem reassembly_integral_error (m l n:ℕ) (hn:0<n) (v:Site n→Spin) (ell:ℝ) (he:0<ell)
    (L:ℝ) (hL:0≤L)
    (hLip:∀ c x y,x∈closedUnitCube→y∈closedUnitCube→‖chartCoeff m l c x-chartCoeff m l c y‖≤L*‖x-y‖):
    (∫ x,‖smoothReassemble m l n hn v ell he x-step n v x‖^2∂unitMeasure)≤
      16*(ell+1/(n:ℝ))^2*(1/(n:ℝ))^2*
        (∑ c:Chart,∑ i:Fin 4,latticeEdgeEnergy n hn i (localGrid m l n v c))+
      2*(Fintype.card Chart:ℝ)*(L/(n:ℝ))^2*(∫ x,‖step n v x‖^2∂unitMeasure):=by
  let f:=fun c:Chart=>fun x:Position=>‖smoothStep n hn (localGrid m l n v c) ell he x-periodicStep n hn (localGrid m l n v c) x‖^2
  let g:=fun x:Position=>‖step n v x‖^2
  have hf(c:Chart):Integrable (f c) unitMeasure :=
    ((continuous_memLp _ (smoothStep_contDiff n hn _ ell he).continuous 2).sub
      (periodicStep_memLp n hn _ 2)).integrable_norm_pow (by norm_num)
  have hg:Integrable g unitMeasure := (step_memLp n v 2).integrable_norm_pow (by norm_num)
  have hi:Integrable (fun x:Position=>‖smoothReassemble m l n hn v ell he x-step n v x‖^2) unitMeasure :=
    ((continuous_memLp _ (smoothReassemble_smooth m l n hn v ell he).continuous 2).sub
      (step_memLp n v 2)).integrable_norm_pow (by norm_num)
  have hh:∀ᵐ x∂unitMeasure, ‖smoothReassemble m l n hn v ell he x-step n v x‖^2≤
      2*(∑ c:Chart,f c x)+2*(Fintype.card Chart:ℝ)*(L/(n:ℝ))^2*g x:=by
    have hcell:∀ᵐ x∂unitMeasure,x∈unitCell:=ae_restrict_mem (MeasurableSet.pi (Set.to_countable _) (fun _ _=>measurableSet_Ico))
    filter_upwards [hcell] with x hx
    obtain ⟨j,hj⟩:=gridCell_cover n hn x hx
    rw [step_on_cell n hn v j x hj]
    unfold f g
    simp_rw [periodicStep_on_cell n hn _ j x hj,step_on_cell n hn _ j x hj]
    exact reassembly_cell_error m l n hn v ell he L hL hLip j x hj
  have hs : Integrable (fun x:Position=>∑ c:Chart,f c x) unitMeasure :=
    integrable_finset_sum _ (fun c _=>hf c)
  have hm := integral_mono_ae hi ((hs.const_mul 2).add (hg.const_mul _)) hh
  change (∫ x,‖smoothReassemble m l n hn v ell he x-step n v x‖^2∂unitMeasure)≤
    (∫ x,2*(∑ c:Chart,f c x)+2*(Fintype.card Chart:ℝ)*(L/(n:ℝ))^2*g x∂unitMeasure) at hm
  have heq:=integral_add (hs.const_mul 2) (hg.const_mul (2*(Fintype.card Chart:ℝ)*(L/(n:ℝ))^2))
  rw [heq,integral_const_mul,integral_const_mul,integral_finset_sum _ (fun c _=>hf c)] at hm
  refine hm.trans ?_
  have ht:∑ c:Chart,(∫ x,f c x∂unitMeasure)≤
      ∑ c:Chart,8*(ell+1/(n:ℝ))^2*(1/(n:ℝ))^2*(∑ i:Fin 4,latticeEdgeEnergy n hn i (localGrid m l n v c)):=by
    apply Finset.sum_le_sum
    intro c _
    exact smoothStep_L2_error n hn _ ell he
  rw [←Finset.mul_sum] at ht
  unfold g
  linarith
end
end XuGap.NativeMagneticGridReassembleEnergy947
#print axioms XuGap.NativeMagneticGridReassembleEnergy947.reassembly_integral_error
