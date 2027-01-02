import ActualOldNativeLiteralSelectorSchedule432
import ActualOldRegisteredOrdinaryInputCoreUnified432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
set_option maxHeartbeats 1000000

def actualOldNativeLiteralStationaryWidth432(x:ℝ):ℝ:=
  (Real.sqrt x)⁻¹*Real.exp ((Real.log (Real.log x))^2)

def actualOldNativeLiteralStationaryRows432(L:ℕ)(bf bc Rsel x:ℝ):ActualPhysicalRowScalars where
  bf:=bf
  t:=actualOldNativeLiteralStationaryWidth432 (x+11*Real.log (L:ℝ)/(3*Real.pi^2))
  bc:=bc
  tc:=actualOldNativeLiteralStationaryWidth432 x
  rsel:=Rsel

def actualOldNativeLiteralStationaryRadius432(x:ℝ):ℝ:=
  (⌈(Real.log x)^2⌉₊:ℝ)

theorem actualOldNativeLiteralStationaryWidthPos432(x:ℝ)(hx:0<x):
    0<actualOldNativeLiteralStationaryWidth432 x:=by
  unfold actualOldNativeLiteralStationaryWidth432
  positivity

theorem actualOldNativeLiteralStationaryWidthEnvelope432(x:ℝ)(hx:0<x):
    actualOldNativeLiteralStationaryWidth432 x=
      Real.exp (-Real.log x/2)*Real.exp ((Real.log (Real.log x))^2):=by
  unfold actualOldNativeLiteralStationaryWidth432
  have hh: -Real.log x/2= -Real.log (Real.sqrt x):=by rw [Real.log_sqrt hx.le];ring
  rw [hh,Real.exp_neg,Real.exp_log (Real.sqrt_pos.2 hx)]

private theorem actualOldNativeStageLogWidth432(x:ℝ)(hx:0<x):
    Real.log (actualOldNativeLiteralStationaryWidth432 x)=
      -Real.log x/2+(Real.log (Real.log x))^2:=by
  rw [actualOldNativeLiteralStationaryWidthEnvelope432 x hx,
    Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp]

/-- Literal original fixed-block coupling trajectory. No independent t/tc
fit: both are τ of their actual neighboring inverse couplings. Their
logarithmic ratio is eventually in [-log 2,log 2]. -/
theorem actualOldNativeLiteralStationaryWidthsComparable432(L:ℕ)(hL:1≤L):
    let ell:=11*Real.log (L:ℝ)/(3*Real.pi^2)
    ∃X0:ℝ,∀x:ℝ,X0≤x→
      let y:=x+ell
      let t:=actualOldNativeLiteralStationaryWidth432 y
      let tc:=actualOldNativeLiteralStationaryWidth432 x
      0<t∧0<tc∧tc≤2*t∧(1/2:ℝ)≤tc/t∧
      t=Real.exp (-Real.log y/2)*Real.exp ((Real.log (Real.log y))^2)∧
      tc=Real.exp (-Real.log x/2)*Real.exp ((Real.log (Real.log x))^2):=by
  intro ell
  have he:0≤ell:=by
    have hlog:=Real.log_nonneg (by exact_mod_cast hL:1≤(L:ℝ))
    unfold ell;positivity
  let X0:=Real.exp 256+ell+3
  refine ⟨X0,fun x hx=>?_⟩
  intro y t tc
  have hx0:0<x:=by unfold X0 at hx;linarith [Real.exp_pos 256]
  have hxell:ell≤x:=by unfold X0 at hx;linarith [Real.exp_pos 256]
  have hxe:Real.exp 256≤x:=by unfold X0 at hx;linarith
  have hy:0<y:=by unfold y;linarith
  let s:=Real.log x
  let u:=Real.log y
  have hs0:256≤s:=by
    unfold s;rw [←Real.log_exp (256:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hxe
  have hs:0<s:=by linarith
  have hsu:s≤u:=Real.log_le_log hx0 (by unfold y;linarith)
  have hu:0<u:=hs.trans_le hsu
  have hu2:u≤s+Real.log 2:=by
    have hh:=Real.log_le_log hy (show y≤2*x by unfold y;linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at hh
    unfold u s;linarith
  have hlog2:Real.log 2≤1:=by
    have hh:=Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))
    norm_num at hh ⊢
    exact hh
  have hlog2lo:(1/2:ℝ)≤Real.log 2:=by
    have hh:=Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ)⁻¹)
    rw [Real.log_inv] at hh
    norm_num at hh ⊢
    linarith
  have hlogu:Real.log s≤Real.log u:=Real.log_le_log hs hsu
  let d:=Real.log u-Real.log s
  have hd:0≤d:=by unfold d;linarith
  have hd1:d≤1/s:=by
    have hh:=Real.log_le_sub_one_of_pos (div_pos hu hs)
    rw [Real.log_div hu.ne' hs.ne'] at hh
    unfold d
    calc
      _≤u/s-1:=hh
      _=(u-s)/s:=by field_simp
      _≤1/s:=div_le_div_of_nonneg_right (by linarith) hs.le
  let k:=Real.sqrt (s+1)
  have hk:0≤k:=Real.sqrt_nonneg _
  have hsq:k^2=s+1:=Real.sq_sqrt (by positivity)
  have hks:8*k≤s:=by
    have h0:0≤s/8:=by positivity
    have hh:k^2≤(s/8)^2:=by
      rw [hsq]
      nlinarith [mul_nonneg (show 0≤s-256 by linarith)
        (show 0≤s+192 by linarith)]
    have hh' := (sq_le_sq₀ hk h0).1 hh
    linarith
  have hslog:Real.log s≤2*k:=by
    have hh:=Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hs)
    rw [Real.log_sqrt hs.le] at hh
    have hsk:Real.sqrt s≤k:=Real.sqrt_le_sqrt (by linarith)
    linarith
  have hulog:Real.log u≤2*k:=by
    have hh:=Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hu)
    rw [Real.log_sqrt hu.le] at hh
    have huk:Real.sqrt u≤k:=Real.sqrt_le_sqrt (by linarith)
    linarith
  have hslog0:0≤Real.log s:=Real.log_nonneg (by linarith)
  have hsqdiff:0≤(Real.log u)^2-(Real.log s)^2:=by nlinarith [mul_nonneg hd (show 0≤Real.log u+Real.log s by linarith)]
  have hsqdiffBound:(Real.log u)^2-(Real.log s)^2≤Real.log 2:=by
    calc
      _=d*(Real.log u+Real.log s):=by unfold d;ring
      _≤(1/s)*(4*k):=mul_le_mul hd1 (by linarith) (by linarith) (by positivity)
      _≤(1/2:ℝ):=by
        rw [one_div,inv_mul_eq_div]
        apply (div_le_iff₀ hs).2
        linarith
      _≤_:=hlog2lo
  have ht:0<t:=actualOldNativeLiteralStationaryWidthPos432 y hy
  have htc:0<tc:=actualOldNativeLiteralStationaryWidthPos432 x hx0
  have hlt:Real.log t= -u/2+(Real.log u)^2:=actualOldNativeStageLogWidth432 y hy
  have hlc:Real.log tc= -s/2+(Real.log s)^2:=actualOldNativeStageLogWidth432 x hx0
  have hratioUp:Real.log (tc/t)≤Real.log 2:=by
    rw [Real.log_div htc.ne' ht.ne',hlt,hlc]
    linarith
  have hratioLow:Real.log (1/2:ℝ)≤Real.log (tc/t):=by
    rw [Real.log_div (by norm_num: (1:ℝ)≠0) (by norm_num:(2:ℝ)≠0),Real.log_one,
      Real.log_div htc.ne' ht.ne',hlt,hlc]
    linarith
  have htp:0<tc/t:=div_pos htc ht
  have hUpper:tc/t≤2:=(Real.log_le_log_iff htp (by norm_num)).1 hratioUp
  exact ⟨ht,htc,(div_le_iff₀ ht).1 hUpper,
    (Real.log_le_log_iff (by norm_num) htp).1 hratioLow,
    actualOldNativeLiteralStationaryWidthEnvelope432 y hy,
    actualOldNativeLiteralStationaryWidthEnvelope432 x hx0⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralStationaryWidthsComparable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralStationaryWidthEnvelope432
