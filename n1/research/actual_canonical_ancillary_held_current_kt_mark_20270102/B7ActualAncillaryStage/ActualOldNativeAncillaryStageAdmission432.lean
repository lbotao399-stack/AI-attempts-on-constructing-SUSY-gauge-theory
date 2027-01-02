import ActualOldNativeCanonicalAncillaryAbsorption432
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open Filter Topology XuGap
noncomputable section
set_option maxHeartbeats 1500000

/-- For the original fixed-band t, actual y=exp(v), and r≤Cr*v²,
all scalar ancillary admissions hold sufficiently far along the same
physical stage. Here x=v/2 is exactly log(1/g), g=1/sqrt y, b is
the literal ceil(500r), and S=t/g is only an auxiliary quotient.
Constants are fixed before periods; P/H are the actual fixed real
per-link and tag prices, not tuned with y. -/
theorem actualOldNativeAncillaryStageAdmission432
    (L:ℕ)(r t:ℝ→ℝ)(Cr ct P H c:ℝ)
    (hCr:0≤Cr)(hct:0<ct)(hP:0≤P)(hH:0≤H)(hc:0<c)
    (hr:∀ᶠ v in atTop,0≤r v ∧ r v≤Cr*v^2)
    (ht:∀ᶠ v in atTop,ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2)≤t v):
    let B0:=2000*Cr+1
    ∀ᶠ v in atTop,
      let x:=v/2
      let y:=Real.exp v
      let g:ℝ:=(Real.sqrt y)⁻¹
      let b:=⌈500*r v⌉₊
      let S:=t v/g
      1≤y ∧ 1≤x ∧ 0<g ∧ g≤1 ∧ x=Real.log (1/g) ∧
      500*r v≤(b:ℝ) ∧ (b:ℝ)≤B0*x^2 ∧
      t v=g*S ∧ 20≤Real.log x ∧
      4*(actualOldNativeCanonicalOwnerGLinear432*(4*(L:ℝ)^4*4*(2*B0+1)^4)+
        P*(4*(L:ℝ)^4*4*(2*B0+1)^4)+H*(5*(4:ℝ)*(2*B0+1)^4))/(c*ct^2)≤x ∧
      ct*Real.exp ((Real.log x)^2/4)≤S:=by
  intro B0
  let Hsize:=4*(actualOldNativeCanonicalOwnerGLinear432*(4*(L:ℝ)^4*4*(2*B0+1)^4)+
        P*(4*(L:ℝ)^4*4*(2*B0+1)^4)+H*(5*(4:ℝ)*(2*B0+1)^4))/(c*ct^2)
  filter_upwards [hr,ht,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (2*Real.exp 20),eventually_ge_atTop (2*Hsize)] with v hrv htv hv2 hvlog hvsize
  let x:=v/2
  let y:=Real.exp v
  let g:ℝ:=(Real.sqrt y)⁻¹
  let b:=⌈500*r v⌉₊
  let S:=t v/g
  have hv0:0≤v:=by linarith
  have hy:1≤y:=Real.one_le_exp hv0
  have hx:1≤x:=by dsimp [x];linarith
  have hgEq:g=Real.exp (-v/2):=by
    unfold g y
    rw [←Real.exp_half,←Real.exp_neg]
    congr 1
    ring
  have hg:0<g:=by rw [hgEq];positivity
  have hg1:g≤1:=by rw [hgEq];exact Real.exp_le_one_iff.mpr (by linarith)
  have hxg:x=Real.log (1/g):=by
    rw [hgEq,one_div,←Real.exp_neg,Real.log_exp]
    dsimp [x];ring
  have hb0:0≤500*r v:=mul_nonneg (by norm_num) hrv.1
  have hb:500*r v≤(b:ℝ):=Nat.le_ceil _
  have hb1:(b:ℝ)<500*r v+1:=Nat.ceil_lt_add_one hb0
  have hb2:(b:ℝ)≤B0*x^2:=by
    have h1:500*r v≤500*(Cr*v^2):=mul_le_mul_of_nonneg_left hrv.2 (by norm_num)
    have hx2:1≤x^2:=by nlinarith
    have he:500*(Cr*v^2)=2000*Cr*x^2:=by dsimp [x];ring
    rw [he] at h1
    unfold B0
    linarith
  have hte:t v=g*S:=by unfold S; field_simp [hg.ne']
  have hxlog:20≤Real.log x:=by
    have he:Real.exp 20≤x:=by dsimp [x];linarith
    exact (Real.le_log_iff_exp_le (by linarith)).2 he
  have hSize:Hsize≤x:=by dsimp [x];linarith
  have hS0:ct*Real.exp ((Real.log v)^2)≤S:=by
    unfold S
    apply (le_div_iff₀ hg).2
    rw [hgEq]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using htv
  have hlogMono:Real.log x≤Real.log v:=Real.log_le_log (by linarith) (by dsimp [x];linarith)
  have hlog0:0≤Real.log x:=Real.log_nonneg hx
  have hsquare:(Real.log x)^2/4≤(Real.log v)^2:=by
    nlinarith [sq_nonneg (Real.log x),mul_nonneg (sub_nonneg.mpr hlogMono)
      (show 0≤Real.log v+Real.log x by linarith)]
  exact ⟨hy,hx,hg,hg1,hxg,hb,hb2,hte,hxlog,hSize,
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsquare) hct.le).trans hS0⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAncillaryStageAdmission432
