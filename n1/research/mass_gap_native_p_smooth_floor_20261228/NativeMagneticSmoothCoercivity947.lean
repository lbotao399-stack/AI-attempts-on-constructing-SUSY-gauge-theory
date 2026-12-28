import XuGap.NativeMagneticPhysicalFloor947
namespace XuGap.NativeMagneticPhysicalFloor947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace Matrix
open XuGap.MagneticSpin947 XuGap.MagneticCoverDescent947 XuGap.MagneticMeasureBounds947 XuGap.MagneticGammaHermitian947
open XuGap.NativeMagneticColorL2947 XuGap.NativeMagneticColorPerturbL2947
open XuGap.NativeMagneticPhysicalRows947 XuGap.NativeMagneticPhysicalPerturb947
open XuGap.NativeMagneticPhysicalFloor947 XuGap.NativeMagneticNeutralLift947
open XuGap.NativeMagneticPerturbBound947 XuGap.NativeMagneticOppositeFloor947
open XuGap.MagneticNeutralPhysicalSlot947

namespace SmoothOpposite

def vHigh (u:SmoothOpposite):ColorL2 :=
  let h:=perturb_rows_mem u.pRow u.nRow u.zHigh u.pRow_cont u.nRow_cont u.zHigh_cont
  colorsOf _ _ _ h.1 h.2.1 h.2.2

def vLow (u:SmoothOpposite):ColorL2 :=
  let h:=perturb_rows_mem (fun _=>0) (fun _=>0) (fun _=>u.zLow) continuous_const continuous_const continuous_const
  colorsOf _ _ _ h.1 h.2.1 h.2.2

theorem vHigh_bound (u:SmoothOpposite) (C:ℝ) (hC:0≤C) (hφ:∀ x,‖phiHaar x‖≤C):
    ‖u.vHigh‖≤2*C*‖u.high‖:=by
  exact perturbation_L2_bound phiHaar C hC hφ u.pRow u.nRow u.zHigh
    (continuous_product_memLp _ _ u.pRow_cont) (continuous_product_memLp _ _ u.nRow_cont)
    (continuous_product_memLp _ _ u.zHigh_cont) _ _ _

theorem vLow_bound (u:SmoothOpposite) (C:ℝ) (hC:0≤C) (hφ:∀ x,‖phiHaar x‖≤C):
    ‖u.vLow‖≤2*C*‖u.low‖:=by
  have h:=perturbation_L2_bound phiHaar C hC hφ (fun _=>0) (fun _=>0) (fun _=>u.zLow)
    (continuous_product_memLp _ _ continuous_const) (continuous_product_memLp _ _ continuous_const)
    (continuous_product_memLp _ _ continuous_const)
    (perturb_rows_mem (fun _=>0) (fun _=>0) (fun _=>u.zLow) continuous_const continuous_const continuous_const).1
    (perturb_rows_mem (fun _=>0) (fun _=>0) (fun _=>u.zLow) continuous_const continuous_const continuous_const).2.1
    (perturb_rows_mem (fun _=>0) (fun _=>0) (fun _=>u.zLow) continuous_const continuous_const continuous_const).2.2
  have he : colorsOf (fun _=>0) (fun _=>0) (fun _=>u.zLow)
      (continuous_product_memLp _ _ continuous_const) (continuous_product_memLp _ _ continuous_const)
      (continuous_product_memLp _ _ continuous_const)=u.low:=by
    rfl
  rw [he] at h
  exact h

theorem vLow_reader_floor (u:SmoothOpposite):
    Real.sqrt 2*‖u.low‖≤‖actualReadCLM u.vLow‖:=by
  let a:=neutralMean u.z 1
  let b:=neutralMean u.z 2
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have h1:=neutral_low_norm_sq a b
  have h2:=low_reader_norm_sq a b
    (perturb_rows_mem (fun _=>0) (fun _=>0) (fun _=>u.zLow) continuous_const continuous_const continuous_const).1
    (perturb_rows_mem (fun _=>0) (fun _=>0) (fun _=>u.zLow) continuous_const continuous_const continuous_const).2.1
  change ‖u.low‖^2=2*(‖a‖^2+‖b‖^2) at h1
  have he : u.vLow=colorRow
      (rowOf (fun x=>perturbPlus (phiHaar x) a b) (perturb_rows_mem (fun _=>0) (fun _=>0) (fun _=>u.zLow) continuous_const continuous_const continuous_const).1)
      (rowOf (fun x=>perturbMinus (phiHaar x) a b) (perturb_rows_mem (fun _=>0) (fun _=>0) (fun _=>u.zLow) continuous_const continuous_const continuous_const).2.1) 0:=by
    apply PiLp.ext
    intro i
    fin_cases i
    · rfl
    · rfl
    · change ((Real.sqrt 2:ℝ):ℂ) • rowOf (fun x=>neutralVariation (phiHaar x) 0 0) (perturb_rows_mem (fun _=>0) (fun _=>0) (fun _=>u.zLow) continuous_const continuous_const continuous_const).2.2=_
      have hz : (fun x=>neutralVariation (phiHaar x) (0:Spin) 0)=(0:HaarRect→Spin):=by
        funext x
        have hg:gamma 0 (0:Spin)=0:=(gammaCLM 0).map_zero
        simp [neutralVariation,hg]
      have hh := (perturb_rows_mem (fun _=>0) (fun _=>0) (fun _=>u.zLow) continuous_const continuous_const continuous_const).2.2
      have hx : rowOf _ hh=0:=by
        unfold rowOf
        apply Lp.ext
        filter_upwards [hh.coeFn_toLp,Lp.coeFn_zero Spin 2 mu] with x hx hy
        rw [hx,hy]
        exact congrFun hz x
      rw [hx,smul_zero]
      change (0:RowL2)=((Real.sqrt 2:ℝ):ℂ) • (0:RowL2)
      simp
  rw [he,h2,h1]
  nlinarith

def perturbedD (u:SmoothOpposite) (eps:ℝ):ColorL2:=u.d0+eps•(u.vLow+u.vHigh)

theorem coercivity_uniform:
    ∃ eps delta:ℝ,0<eps ∧ 0<delta ∧ ∀ u:SmoothOpposite,delta*‖u.original‖≤‖u.perturbedD eps‖:=by
  obtain ⟨C,hC,hφ⟩:=phiHaar_bound
  let g:=Real.sqrt (4*Real.pi)
  let c:=Real.sqrt 2
  let B:=2*C
  have hg:0<g:=by unfold g; positivity
  have hc:0<c:=by unfold c; positivity
  have hB:0≤B:=by unfold B; positivity
  obtain ⟨lam,eps,hlam,heps,heps1,h1,h2,h3⟩:=choose_perturb_smallness g c B hg hc hB
  let delta:=(eps*c/2)/(lam+1)
  have hδ:0<delta:=by unfold delta; positivity
  refine ⟨eps,delta,heps,hδ,?_⟩
  intro u
  have h:=projected_perturbation_floor u.d0 u.vLow u.vHigh actualReadCLM g c B eps lam
    ‖u.low‖ ‖u.high‖ hg hc hB heps hlam (norm_nonneg _) (norm_nonneg _) u.complement_floor
    (u.vLow_bound C hC hφ) (u.vHigh_bound C hC hφ) actualReadCLM_norm u.d0_reader_zero u.vLow_reader_floor h1 h2 h3
  have ht:‖u.original‖≤‖u.low‖+‖u.high‖:=by rw [u.split]; exact norm_add_le _ _
  exact (mul_le_mul_of_nonneg_left ht hδ.le).trans h

end SmoothOpposite
end
end XuGap.NativeMagneticPhysicalFloor947
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.vHigh_bound
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.vLow_bound
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.vLow_reader_floor
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.coercivity_uniform
