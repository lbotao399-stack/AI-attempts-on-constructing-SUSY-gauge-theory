import RootedMarkRows
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact two-endpoint Duhamel difference of the literal regular
heat matrices. A first mark costs a polynomial in u, not volume or
exp(+const*u). No common eigenbasis at the two fields is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Mark
open Paper Matrix Filter NormedSpace Set MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator Topology Interval
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

def entryCLM (p q:Component N) : FieldOp N→L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A=>A p q
    map_add' := fun _ _=>rfl
    map_smul' := fun _ _=>rfl }

theorem entryCLM_apply (p q:Component N) (A:FieldOp N) : entryCLM p q A = A p q := rfl

theorem root_integral_le {u:ℝ} (hu:0≤u) (a:Component N) {F:ℝ→FieldOp N}
    (hF:Continuous F) {M:ℝ} (h:∀ t∈Icc 0 u,rootCost localRate a (F t)≤M) :
    rootCost localRate a (∫ t in 0..u,F t)≤u*M := by
  have hCLM (p q:Component N) :
      (∫ t in 0..u,F t) p q=∫ t in 0..u,F t p q := by
    have hI : IntervalIntegrable F volume 0 u := hF.intervalIntegrable _ _
    exact ((entryCLM p q).intervalIntegral_comp_comm hI).symm
  have hcont (p q:Component N) : Continuous (fun t=>weight localRate a p*weight localRate a q*‖F t p q‖) := by
    have h' : Continuous fun t=>F t p q := (entryCLM p q).continuous.comp hF
    exact continuous_const.mul h'.norm
  calc
    rootCost localRate a (∫ t in 0..u,F t)≤∑ p,∑ q,
      weight localRate a p*weight localRate a q*(∫ t in 0..u,‖F t p q‖) := by
      unfold rootCost
      apply Finset.sum_le_sum
      intro p _
      apply Finset.sum_le_sum
      intro q _
      rw [hCLM]
      exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hu)
        (mul_nonneg (weight_pos ..).le (weight_pos ..).le)
    _=∫ t in 0..u,rootCost localRate a (F t) := by
      unfold rootCost
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro p _
        rw [intervalIntegral.integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro q _
          rw [intervalIntegral.integral_const_mul]
        · intro q _; exact (hcont p q).intervalIntegrable _ _
      · intro p _
        exact (continuous_finsetSum _ fun q _=>hcont p q).intervalIntegrable _ _
    _≤∫ t in 0..u,M := by
      apply intervalIntegral.integral_mono_on hu
      · exact ((root_continuous localRate a).comp hF).intervalIntegrable _ _
      · exact continuous_const.intervalIntegrable _ _
      · exact h
    _=u*M := by simp

theorem damping_deriv_left (cut:Paper.Lattice N) (U:GaugeField N) (t:ℝ) :
    HasDerivAt (damping cut U) (damping cut U t*((-2:ℝ)•actualAbs cut U)) t := by
  have he : damping cut U = (fun t:ℝ=>exp (t•((-2:ℝ)•actualAbs cut U))) := by
    funext t
    unfold damping
    rw [smul_smul,mul_comm t (-2)]
  rw [he]
  exact hasDerivAt_exp_smul_const ((-2:ℝ)•actualAbs cut U) t

theorem damping_deriv_right (cut:Paper.Lattice N) (U:GaugeField N) (t:ℝ) :
    HasDerivAt (damping cut U) (((-2:ℝ)•actualAbs cut U)*damping cut U t) t := by
  have he : damping cut U = (fun t:ℝ=>exp (t•((-2:ℝ)•actualAbs cut U))) := by
    funext t
    unfold damping
    rw [smul_smul,mul_comm t (-2)]
  rw [he]
  exact hasDerivAt_exp_smul_const' ((-2:ℝ)•actualAbs cut U) t

theorem damping_continuous (cut:Paper.Lattice N) (U:GaugeField N) :
    Continuous (damping cut U) :=
  continuous_iff_continuousAt.mpr fun t=>(damping_deriv_left cut U t).continuousAt

def duhamelMark (cut:Paper.Lattice N) (U V:GaugeField N) (u t:ℝ) : FieldOp N :=
  ((-2:ℝ)• (damping cut U t*(actualAbs cut U-actualAbs cut V)*damping cut V (u-t)))

theorem duhamel_continuous (cut:Paper.Lattice N) (U V:GaugeField N) (u:ℝ) :
    Continuous (duhamelMark cut U V u) := by
  unfold duhamelMark
  exact (((damping_continuous cut U).mul continuous_const).mul
    ((damping_continuous cut V).comp (continuous_const.sub continuous_id))).const_smul (-2:ℝ)

theorem actual_duhamel (cut:Paper.Lattice N) (U V:GaugeField N) (u:ℝ) :
    damping cut U u-damping cut V u=∫ t in 0..u, duhamelMark cut U V u t := by
  let F := fun t:ℝ=>damping cut U t*damping cut V (u-t)
  have h : ∀ t:ℝ,HasDerivAt F (duhamelMark cut U V u t) t := by
    intro t
    have h1:=damping_deriv_left cut U t
    have ht : HasDerivAt (fun s:ℝ=>u-s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub u
    have h2 : HasDerivAt (fun s:ℝ=>damping cut V (u-s))
        ((-1:ℝ)•(((-2:ℝ)•actualAbs cut V)*damping cut V (u-t))) t :=
      (damping_deriv_right cut V (u-t)).scomp t ht
    have hf := h1.mul h2
    have he : (damping cut U t*((-2:ℝ)•actualAbs cut U))*damping cut V (u-t)+
        damping cut U t*((-1:ℝ)•(((-2:ℝ)•actualAbs cut V)*damping cut V (u-t))) =
        duhamelMark cut U V u t := by
      unfold duhamelMark
      simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_sub,sub_mul,smul_sub,mul_assoc]
      module
    rw [he] at hf
    exact hf
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=u) (fun t _=>h t)
    ((duhamel_continuous cut U V u).intervalIntegrable _ _)
  symm
  rw [hh]
  simp [F,damping]

theorem duhamel_mark_root (cut:Paper.Lattice N) (U V:GaugeField N) (hU:Regular U) (hV:Regular V)
    {u:ℝ} (hu:0≤u) (a:Component N) :
    rootCost localRate a (damping cut U u-damping cut V u) ≤
      (2*u*localCost^2*Real.exp (-u/2))*rootCost localRate a (actualAbs cut U-actualAbs cut V) := by
  rw [actual_duhamel]
  let Δ := actualAbs cut U-actualAbs cut V
  have hM (t:ℝ) (ht:t∈Icc 0 u) :
      rootCost localRate a (duhamelMark cut U V u t)≤
        2*localCost^2*Real.exp (-u/2)*rootCost localRate a Δ := by
    have hl := (actual_damping_weighted_columns cut U hU ht.1).1
    have hr := (actual_damping_weighted_rows cut V hV (sub_nonneg.mpr ht.2)).1
    have h1 := root_mul_left localRate_pos.le a Δ hl
    have h2 := root_mul_right localRate_pos.le a (damping cut U t*Δ) hr
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg localCost_nonneg (Real.exp_nonneg (- (u-t)/2)))
    unfold duhamelMark
    rw [root_smul,show |(-2:ℝ)|=2 by norm_num]
    change 2*rootCost localRate a (damping cut U t*Δ*damping cut V (u-t))≤_
    apply (mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num)).trans
    have he : (-(t:ℝ)/2)+(-(u-t)/2)= -u/2 := by ring
    rw [←he,Real.exp_add]
    ring_nf
    exact le_rfl
  apply (root_integral_le hu a (duhamel_continuous cut U V u) hM).trans
  change u*(2*localCost^2*Real.exp (-u/2)*rootCost localRate a Δ)≤_
  ring_nf
  exact le_rfl

#print axioms actual_duhamel
#print axioms root_integral_le
#print axioms duhamel_mark_root
end Step18Aux.LocalHeat.Mark
