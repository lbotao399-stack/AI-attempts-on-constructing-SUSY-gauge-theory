import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed-stage scalar margins. A is the original very-large threshold
exp(-49*v/100); t is the fine threshold, tc the coarse threshold, and
e is the actual original weak FinalCap bounded by the earlier radius
lemma. The two raw chord coefficients use literal L,K and no fitted
smallness. -/
namespace Step17Source.Occupied.Marked
open Filter Topology
noncomputable section
set_option maxHeartbeats 500000

theorem actualOldNativeOriginalWeakFinalCapLimit432
    (e:ℝ→ℝ)(Ce:ℝ)(hCe:0≤Ce)
    (he:∀ᶠ v in atTop,0≤e v∧e v≤Ce*(1+v^2)*Real.exp (-(49:ℝ)/100*v)):
    Tendsto e atTop (𝓝 0):=by
  have hsign:∀v:ℝ,-((49/100:ℝ)*v)=-(49:ℝ)/100*v:=by intro v;ring
  have hsign':∀v:ℝ,-(49/100:ℝ)*v=-(49:ℝ)/100*v:=by intro v;ring
  have h0:Tendsto (fun v:ℝ=>Real.exp (-(49:ℝ)/100*v)) atTop (𝓝 0):=by
    simpa only [Real.rpow_zero,one_mul,hsign,hsign'] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (49/100:ℝ) (by norm_num)
  have h2:Tendsto (fun v:ℝ=>v^2*Real.exp (-(49:ℝ)/100*v)) atTop (𝓝 0):=by
    simpa [Real.rpow_natCast,hsign] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (49/100:ℝ) (by norm_num)
  have hh:Tendsto (fun v:ℝ=>Ce*(1+v^2)*Real.exp (-(49:ℝ)/100*v)) atTop (𝓝 0):=by
    convert (h0.add h2).const_mul Ce using 1
    · ext v; ring
    · ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (he.mono fun _ hv=>hv.1) (he.mono fun _ hv=>hv.2)

/-- The selector is fixed before L and all v. The literal original
lower band t≥exp(-v/2) rules out arbitrarily small fitted t. -/
theorem actualOldNativeOriginalSelectorDelay432
    (L:ℕ)(hL:0<L)(r t:ℝ→ℝ)(cr s:ℝ)(hc:0<cr)(hs:0<s)
    (hr:∀ᶠ v in atTop,cr*v^2≤r v)
    (ht:∀ᶠ v in atTop,Real.exp (-v/2)≤t v):
    ∀ᶠ v in atTop,s*Real.log (2/t v)≤(L:ℝ)*(r v-1):=by
  let B:=s*(|Real.log 2|+1)+(L:ℝ)
  have hL0:(0:ℝ)<(L:ℝ):=by exact_mod_cast hL
  have hB:0≤B:=by dsimp [B];positivity
  filter_upwards [hr,ht,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (B/((L:ℝ)*cr))] with v hrv htv hv hvB
  have hv0:0≤v:=by linarith
  have htp:0<t v:=(Real.exp_pos _).trans_le htv
  have hlog:-v/2≤Real.log (t v):=by rw [←Real.log_exp (-v/2)];exact Real.log_le_log (Real.exp_pos _) htv
  have hlog2:Real.log (2/t v)≤Real.log 2+v/2:=by
    rw [Real.log_div (by norm_num) htp.ne'];linarith
  have hBv:B≤(L:ℝ)*cr*v:=by
    simpa [mul_comm,mul_left_comm,mul_assoc] using (div_le_iff₀ (mul_pos hL0 hc)).1 hvB
  have hBv2:B*v≤(L:ℝ)*cr*v^2:=by nlinarith only [mul_le_mul_of_nonneg_right hBv hv0]
  have h1:s*Real.log (2/t v)≤s*(Real.log 2+v/2):=mul_le_mul_of_nonneg_left hlog2 hs.le
  have h2:s*(Real.log 2+v/2)+(L:ℝ)≤B*v:=by
    dsimp [B]
    have hh:Real.log 2≤|Real.log 2|:=le_abs_self _
    have hh':0≤|Real.log 2|:=abs_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left hh hs.le,
      mul_nonneg (mul_nonneg hs.le hh') (sub_nonneg.mpr hv),
      mul_nonneg hs.le hv0, mul_nonneg hL0.le (sub_nonneg.mpr hv)]
  have h3:(L:ℝ)*cr*v^2≤(L:ℝ)*r v:=by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hrv hL0.le
  nlinarith only [h1,h2,hBv2,h3]

theorem actualOldNativeOriginalWeakScalarAdmissions432
    (L K p:ℕ)(hL:0<L)(r t tc e:ℝ→ℝ)(cr s δf δF δQ Ce:ℝ)
    (hc:0<cr)(hs:0<s)(hδf:0≤δf)(hF:0<δF)(hQ:0<δQ)(hCe:0≤Ce)
    (hr:∀ᶠ v in atTop,cr*v^2≤r v)
    (ht:∀ᶠ v in atTop,Real.exp (-v/2)≤t v∧t v≤Real.exp (-(49:ℝ)/100*v))
    (htc:∀ᶠ v in atTop,0≤tc v∧tc v≤2*t v)
    (he:∀ᶠ v in atTop,0≤e v∧e v≤Ce*(1+v^2)*Real.exp (-(49:ℝ)/100*v)):
    ∀ᶠ v in atTop,
      let A:=Real.exp (-(49:ℝ)/100*v)
      let P:=fun a:ℝ=>6*a*(2*((2*L+2*K+2:ℕ):ℝ)+2)
      0<t v ∧ tc v≤1 ∧
      96*(p:ℝ)^10*(2*(δf*t v))<δF ∧
      3*(K:ℝ)*P A<1 ∧ 3*(K:ℝ)*P A<δF ∧
      3*(K:ℝ)*P (t v)<1 ∧ 3*(K:ℝ)*P (t v)<δF ∧
      25*(K:ℝ)*e v<1 ∧ 3*(K:ℝ)*e v<δF ∧
      (25*(K:ℝ)*e v)^2/2<δQ ∧
      s*Real.log (2/t v)≤(L:ℝ)*(r v-1):=by
  let A:ℝ→ℝ:=fun v=>Real.exp (-(49:ℝ)/100*v)
  let P:ℝ:=18*(K:ℝ)*(2*((2*L+2*K+2:ℕ):ℝ)+2)
  let C:ℝ:=192*(p:ℝ)^10*δf
  have hP:0≤P:=by dsimp [P];positivity
  have hC:0≤C:=by dsimp [C];positivity
  have hAlim:Tendsto A atTop (𝓝 0):=by
    apply actualOldNativeOriginalWeakFinalCapLimit432 A 1 (by norm_num)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with v hv
    refine ⟨Real.exp_nonneg _,?_⟩
    dsimp [A]
    nlinarith only [mul_nonneg (sq_nonneg v) (Real.exp_nonneg (-(49:ℝ)/100*v))]
  have htlim:Tendsto t atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAlim
      (ht.mono fun _ hv=>(Real.exp_nonneg _).trans hv.1) (ht.mono fun _ hv=>hv.2)
  have helim:=actualOldNativeOriginalWeakFinalCapLimit432 e Ce hCe he
  have hQp:0<Real.sqrt (2*δQ):=Real.sqrt_pos.mpr (by positivity)
  have hTlim:Tendsto (fun v=>2*t v) atTop (𝓝 0):=by simpa using htlim.const_mul (2:ℝ)
  have hClim:Tendsto (fun v=>C*t v) atTop (𝓝 0):=by simpa using htlim.const_mul C
  have hPlim:Tendsto (fun v=>P*A v) atTop (𝓝 0):=by simpa using hAlim.const_mul P
  have hElim:Tendsto (fun v=>25*(K:ℝ)*e v) atTop (𝓝 0):=by simpa using helim.const_mul (25*(K:ℝ))
  have hE3lim:Tendsto (fun v=>3*(K:ℝ)*e v) atTop (𝓝 0):=by simpa using helim.const_mul (3*(K:ℝ))
  filter_upwards [ht,htc,he,hTlim.eventually (gt_mem_nhds (by norm_num: (0:ℝ)<1)),
    hClim.eventually (gt_mem_nhds hF),
    hPlim.eventually (gt_mem_nhds (lt_min (by norm_num : (0:ℝ)<1) hF)),
    hElim.eventually (gt_mem_nhds (lt_min (by norm_num : (0:ℝ)<1) hQp)),
    hE3lim.eventually (gt_mem_nhds hF),
    actualOldNativeOriginalSelectorDelay432 L hL r t cr s hc hs hr (ht.mono fun _ hv=>hv.1)] with v htv htcv hev htv1 hCv hPv hEv hE3v hsel
  have hpt:0<t v:=(Real.exp_pos _).trans_le htv.1
  have hA0:0≤A v:=Real.exp_nonneg _
  have hPA: P*A v < min 1 δF:=hPv
  have hPt:P*t v<min 1 δF:=(mul_le_mul_of_nonneg_left htv.2 hP).trans_lt hPA
  have hE0:0≤25*(K:ℝ)*e v:=mul_nonneg (by positivity) hev.1
  have hEs:25*(K:ℝ)*e v<Real.sqrt (2*δQ):=hEv.trans_le (min_le_right _ _)
  have hsq:(25*(K:ℝ)*e v)^2<(Real.sqrt (2*δQ))^2:=(sq_lt_sq₀ hE0 hQp.le).2 hEs
  rw [Real.sq_sqrt (by positivity : 0≤2*δQ)] at hsq
  refine ⟨hpt,htcv.2.trans htv1.le,?_,?_,?_,?_,?_,hEv.trans_le (min_le_left _ _),hE3v,?_,hsel⟩
  · change C*t v<δF at hCv
    dsimp [C] at hCv
    nlinarith only [hCv]
  · have hh:=hPA.trans_le (min_le_left _ _)
    dsimp [P,A] at hh
    nlinarith only [hh]
  · have hh:=hPA.trans_le (min_le_right _ _)
    dsimp [P,A] at hh
    nlinarith only [hh]
  · have hh:=hPt.trans_le (min_le_left _ _)
    dsimp [P] at hh
    nlinarith only [hh]
  · have hh:=hPt.trans_le (min_le_right _ _)
    dsimp [P] at hh
    nlinarith only [hh]
  · linarith only [hsq]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalWeakFinalCapLimit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalSelectorDelay432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalWeakScalarAdmissions432
