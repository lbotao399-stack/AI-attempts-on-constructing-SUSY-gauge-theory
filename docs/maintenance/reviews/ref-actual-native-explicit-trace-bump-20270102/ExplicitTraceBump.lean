import Paper.Target

/-! A parameterized normalized version of Paper.Step24.smooth_cutoff.
    The operator-norm identity proof body is copied from the actual Step24.
    SOURCE CANDIDATE; no native replay receipt. -/
namespace Paper
open Matrix Complex MeasureTheory Finset
open scoped Topology ContDiff Matrix.Norms.L2Operator
noncomputable section
attribute [local instance] YM.CF.opCStarAlgebra

lemma explicitBump_size_trace (g : SU2) : ‖g.val-1‖^2=|2-(trace g.val).re| := by
  obtain ⟨u,d⟩ := mem_specialUnitaryGroup_iff.mp g.property
  have a : star g.val=adjugate g.val := by
    have h1 : g.val*adjugate g.val=1 := by rw [mul_adjugate,d,one_smul]
    calc _ = star g.val*(g.val*adjugate g.val) := by rw [h1,mul_one]
      _ = _ := by rw [← mul_assoc,mem_unitaryGroup_iff'.mp u,one_mul]
  have e : star (g.val-1)*(g.val-1)=((2-(trace g.val).re : ℝ):ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have s : star g.val+g.val=trace g.val • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [a]; ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two,trace_fin_two,add_comm]
    have r : trace g.val=((trace g.val).re:ℂ) := by
      have := congrArg trace a
      refine Complex.ext (by simp) ?_
      have t : star (trace g.val)=trace g.val := by
        rw [← trace_conjTranspose]; change trace (star g.val)=_
        rw [a]; simp [adjugate_fin_two,trace_fin_two,add_comm]
      simpa using Complex.conj_eq_iff_im.mp t
    calc _ = star g.val*g.val+1-(star g.val+g.val) := by rw [star_sub,star_one]; noncomm_ring
      _ = _ := by
        rw [mem_unitaryGroup_iff'.mp u,s,r]
        ext i j; simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; push_cast
        simp only [ofReal_re]; ring
  have n := CStarRing.norm_star_mul_self (x:=g.val-1)
  rw [e,norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs] at n
  rw [sq,n]

def explicitTraceGap (g : SU2) : ℝ := 2-(trace g.val).re

lemma explicitTraceGap_nonneg (g : SU2) : 0 ≤ explicitTraceGap g := by
  unfold explicitTraceGap
  have b : ∀ i, ‖g.val i i‖ ≤ 1 := fun i =>
    entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.mp g.property).1 i i
  rw [trace_fin_two,add_re]
  linarith [(re_le_norm (g.val 0 0)).trans (b 0),
    (re_le_norm (g.val 1 1)).trans (b 1)]

lemma explicitTraceGap_norm (g : SU2) : ‖g.val-1‖^2=explicitTraceGap g := by
  simpa [explicitTraceGap, abs_of_nonneg (explicitTraceGap_nonneg g)] using
    explicitBump_size_trace g

def explicitBump (r : ℝ) (g : SU2) : ℝ :=
  expNegInvGlue (r-explicitTraceGap g)/expNegInvGlue r

lemma explicitBump_nonneg (r : ℝ) (g : SU2) : 0≤explicitBump r g :=
  div_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

lemma explicitBump_one {r : ℝ} (hr : 0<r) : explicitBump r 1=1 := by
  have h : explicitTraceGap (1:SU2)=0 := by
    unfold explicitTraceGap
    change 2-(trace (1:Matrix (Fin 2) (Fin 2) ℂ)).re=0
    rw [trace_one]; norm_num
  rw [explicitBump,h,sub_zero,div_self (expNegInvGlue.pos_of_pos hr).ne']

lemma explicitBump_le_one {r : ℝ} (hr : 0<r) (g : SU2) :
    explicitBump r g≤1 := by
  unfold explicitBump
  apply (div_le_one (expNegInvGlue.pos_of_pos hr)).mpr
  exact expNegInvGlue.monotone (by linarith [explicitTraceGap_nonneg g])

lemma explicitBump_support {r : ℝ} (g : SU2) (h : explicitBump r g ≠ 0) :
    ‖g.val-1‖^2<r := by
  by_contra h0
  rw [explicitTraceGap_norm] at h0
  have q : r-explicitTraceGap g≤0 := by linarith
  exact h (by unfold explicitBump; rw [expNegInvGlue.zero_of_nonpos q,zero_div])

lemma explicitBump_cutoff {r : ℝ} (hr : 0<r) (hq : r≤1/1000000) :
    IsCutoff (explicitBump r) := by
  let f : ℝ → ℝ := fun x => expNegInvGlue (r-(2-x))/expNegInvGlue r
  have hf : ContDiff ℝ ∞ f :=
    ((expNegInvGlue.contDiff (n:=⊤)).comp
      (contDiff_const.sub (contDiff_const.sub contDiff_id))).div_const _
  refine ⟨⟨f,hf,fun _=>rfl⟩,explicitBump_nonneg r,?_,fun g h=>?_⟩
  · rw [explicitBump_one hr]; norm_num
  have h := explicitBump_support g h
  nlinarith [norm_nonneg (g.val-1)]

/-- Exact scalar correction after shifting b=β+2/r², written in trace-gap
    units s=2 price. It uses no logarithm at a cutoff zero. -/
lemma explicitBump_star_formula {r s : ℝ} (hr : 0<r) (hs : s<r) :
    (expNegInvGlue (r-s)/expNegInvGlue r)*Real.exp (s/r^2)
      =Real.exp (-(s^2)/(r^2*(r-s))) := by
  have hp : 0<r-s := sub_pos.mpr hs
  simp only [expNegInvGlue,if_neg (not_le.mpr hp),if_neg (not_le.mpr hr)]
  rw [←Real.exp_sub,←Real.exp_add]
  congr 1
  field_simp [hr.ne',hp.ne']
  <;> ring

lemma explicitBump_star_le_one {r : ℝ} (hr : 0<r) (g : SU2) :
    explicitBump r g * Real.exp (explicitTraceGap g/r^2)≤1 := by
  by_cases hs : explicitTraceGap g<r
  · unfold explicitBump
    rw [explicitBump_star_formula hr hs]
    exact Real.exp_le_one_iff.mpr (by
      have hp : 0≤explicitTraceGap g^2 := sq_nonneg _
      have hq : 0<r^2*(r-explicitTraceGap g) := mul_pos (sq_pos_of_pos hr) (sub_pos.mpr hs)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) hq.le)
  · have hh : r-explicitTraceGap g≤0 := by linarith
    unfold explicitBump
    rw [expNegInvGlue.zero_of_nonpos hh,zero_div,zero_mul]
    norm_num

#print axioms explicitTraceGap_norm
#print axioms explicitBump_support
#print axioms explicitBump_cutoff
#print axioms explicitBump_star_formula
#print axioms explicitBump_star_le_one
end
end Paper
