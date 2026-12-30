import YM.CF.Toron.Margin

/-!
# The good fields keep an eighth of the weight along every sequence of couplings

This applies `margin` and `fair` when the inverse coupling `x` tends to infinity and the side `N`
of the torus is at least `log x`. The distance to the harmful background is `N⁻¹²`.
-/

set_option autoImplicit false
noncomputable section
namespace YM.CF.Toron
open Filter Function NormedSpace Lattice Finset Cube SU Fock Lat Spire Scroll Peaks Drapes Rush Tulip Pastry Scree Girt Gall Branch Dial
open Skye RG Laic
open Sods Wilson PathData Precision Tree Work.F03
open MeasureTheory Cascade Vale CF.Paige Vault Nova
open YM.CF.Fixed YM.CF.Fixed.Extensive YM.CF.Graph YM.CF.Mint
open scoped Topology

/-- The price is at most a constant times the volume, if the side is at least `log x`. -/
lemma price_le {T k h C : ℝ} : ∃ K : ℝ,0 < K ∧ ∀ (N : Side) (x : ℝ),Real.log x ≤ N.val →
    price T k h C (((More N).val:ℝ)^4) x ≤ K*(N.val:ℝ)^4 := by
  set c := 4*Real.log T+(6*k+1)+(12*(h/2+C^2/2)+1)
  set d := (Module.finrank ℝ group.Mat:ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨16*|c|+2*d+8*d*Real.log 4+1,by positivity,fun N x hx => ?_⟩
  have h1 : (1:ℝ) ≤ N.val := by exact_mod_cast N.property
  have h2 : (1:ℝ) ≤ (N.val:ℝ)^4 := one_le_pow₀ h1
  have h3 : (N.val:ℝ) ≤ (N.val:ℝ)^4 := le_self_pow₀ h1 (by norm_num)
  have e : ((More N).val:ℝ)^4=16*(N.val:ℝ)^4 := by unfold More; push_cast; ring
  unfold price; rw [e]
  have k1 : 16*(N.val:ℝ)^4*c ≤ 16*(N.val:ℝ)^4*|c| := mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)
  have k2 : d*Real.log x ≤ d*(N.val:ℝ)^4 := mul_le_mul_of_nonneg_left (hx.trans h3) hd
  have k3 : d*Real.log 4 ≤ d*Real.log 4*(N.val:ℝ)^4 := le_mul_of_one_le_right (by positivity) h2
  calc 16*(N.val:ℝ)^4*c+4*(d*(Real.log x/2+(Real.log 4+Real.log 4)))+1
      =16*(N.val:ℝ)^4*c+2*(d*Real.log x)+8*(d*Real.log 4)+1 := by ring
    _ ≤ 16*(N.val:ℝ)^4*|c|+2*(d*(N.val:ℝ)^4)+8*(d*Real.log 4*(N.val:ℝ)^4)+(N.val:ℝ)^4 := by linarith
    _=_ := by ring

/-- The arithmetic behind `steady`: a shift by `n⁻¹²` changes the action by at most 1. -/
lemma small_move {n g s t B L w σ K q r : ℝ} (hw : 0 < w) (hσ : 0 < σ) (hK : 0 ≤ K) (hq : 0 ≤ q) (hr : q ≤ r) (s0 : 0 ≤ s)
    (st : 2*s ≤ t) (hs : B*s^2 ≤ 2*(K*n^4)/w) (hL : L*t^2 ≤ 1) (n4 : 4 ≤ n) (nK : 69120*(2*K*r/w+1/(4*σ)) ≤ n)
    (g0 : 0 ≤ g) (hg : n^12*g=1) : (2*n)^4*(2*s*(540*(2*n)*g*(2*s)))*(B*q+L/σ) ≤ 1 := by
  have n0 : 0 < n := by linarith
  have hΛ : s^2*L ≤ 1/4 := by
    rcases le_total L 0 with h|h
    · nlinarith [sq_nonneg s]
    · have h2 : s^2 ≤ t^2/4 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 h]
  have h1 : s^2*(B*q+L/σ) ≤ 2*K*n^4*r/w+1/(4*σ) := by
    have a1 : s^2*(B*q) ≤ 2*(K*n^4)/w*r := by
      rw [← mul_assoc,mul_comm (s^2) B]
      exact mul_le_mul hs hr hq (by positivity)
    have a2 : s^2*(L/σ) ≤ 1/4/σ := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hΛ hσ.le
    calc s^2*(B*q+L/σ)=s^2*(B*q)+s^2*(L/σ) := by ring
      _ ≤ _ := add_le_add a1 a2
      _=_ := by field_simp
  have n1 : 1 ≤ n^4 := one_le_pow₀ (by linarith)
  have h2 : 2*K*n^4*r/w+1/(4*σ) ≤ n^4*(2*K*r/w+1/(4*σ)) := by
    have : 1/(4*σ) ≤ n^4*(1/(4*σ)) := le_mul_of_one_le_left (by positivity) n1
    calc _ ≤ 2*K*n^4*r/w+n^4*(1/(4*σ)) := by linarith
      _=_ := by ring
  set c := 2*K*r/w+1/(4*σ)
  calc (2*n)^4*(2*s*(540*(2*n)*g*(2*s)))*(B*q+L/σ)=69120*n^5*g*(s^2*(B*q+L/σ)) := by ring
    _ ≤ 69120*n^5*g*(n^4*c) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _=(69120*c)*(n^9*g) := by ring
    _ ≤ n*(n^9*g) := by gcongr
    _=(n^12*g)/n^2 := by field_simp
    _ ≤ 1 := by rw [hg]; exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))

/-- `fair` in one step: fields of the typical size `s² ≈ N⁴/β` tolerate a shift of relative size `N⁻¹²`. -/
theorem fair_at {N : Side} {R : GramM N} {K w σ γ C Λ s : ℝ} (hK : 0 ≤ K) (hw : 0 < w) (hC : 0 ≤ C) (W : Ward R)
    (X : R.path.Bounds R.funds σ C Λ) (hg : R.funds.direct ≤ γ) (hb : 0 ≤ R.beta) (s0 : 0 ≤ s)
    (hs : R.beta*s^2 ≤ 2*(K*(N.val:ℝ)^4)/w) (st : 2*s ≤ R.p.threshold) (t1 : R.p.threshold ≤ 1)
    (hc : (N.val:ℝ)^2*R.p.threshold*(4*group.colorScale) ≤ 1) (hL : Λ*R.p.threshold^2 ≤ 1) (n4 : (4:ℝ) ≤ N.val)
    (nK : 69120*(2*K*(6*(|γ|+C^2/|σ|)+2*C/|σ|)/w+1/(4*|σ|)) ≤ N.val)
    (hm : angle R ≤ 2*∫ U,mass (R.path.inChannels R.funds R.p R.beta) s U ∂prior group (More N)) : Fair R := by
  have hsc := group.colorScale_pos
  have hσ := X.width
  set n : ℝ := (N.val:ℝ) with hn
  set t := R.p.threshold
  set r := 6*(|γ|+C^2/|σ|)+2*C/|σ|
  have n0 : 0 < n := by linarith
  have eM : ((More N).val:ℝ)=2*n := by rw [hn]; unfold More; push_cast; ring
  have e12 : n^12*gap N=1 := by unfold gap; exact mul_inv_cancel₀ (by positivity)
  have g0 := gap_pos N
  have gs : gap N ≤ (4^12)⁻¹ := by
    unfold gap; exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) n4 12)
  have ng : n*gap N ≤ (4^11)⁻¹ := by
    have : n*gap N=(n^11)⁻¹ := by unfold gap; change n*(n^12)⁻¹=_; field_simp
    rw [this]; exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) n4 11)
  refine fair (s:=s) W X hb s0 st (st.trans t1) hm ?_ g0.le (gs.trans (by norm_num)) ?_ ?_ (by decide)
  · rw [eM]
    calc (2*n)^2*(group.colorScale*s) ≤ (2*n)^2*(group.colorScale*(t/2)) := by gcongr; linarith
      _=(n^2*t*(4*group.colorScale))/2 := by ring
      _ ≤ 1/2 := by linarith
  · rw [eM]; norm_num at ng ⊢; linarith
  · rw [eM]
    have hr : Near.rateOf R.funds σ C ≤ r := by
      unfold Near.rateOf; change _ ≤ 6*(|γ|+C^2/|σ|)+2*C/|σ|
      rw [abs_of_pos hσ]; linarith [hg.trans (le_abs_self γ)]
    have hr0 : 0 ≤ Near.rateOf R.funds σ C := by have := R.funds.quadratic_pos; unfold Near.rateOf; positivity
    rw [abs_of_pos hσ] at nK
    exact small_move hw hσ hK hr0 hr s0 st hs hL n4 nK g0.le e12

set_option maxHeartbeats 800000 in
theorem steady {x β Λ : ℕ→ℝ} {N : ℕ→Side} {w γ σ C T : ℝ} (P : RangeH x β (1/2) 2) (hw : 0 < w) (hC : 0 ≤ C)
    (hN : Tendsto (eur N) atTop atTop) (hl : ∀ᶠ i in atTop,lum x i ≤ eur N i) (hA : Aqua (eur N) (tame x)) (hT : 1 ≤ T)
    (salt : ∀ u : ℝ,0 < u → ∫ U,saltWeight group u (saltBudget w) U ∂group.probHaar ≤ T*shellMass group u)
    (hv : ∀ᶠ i in atTop,price T (saltBudget w) γ C (((More (N i)).val:ℝ)^4) (x i) ≤ w/16*vast x i)
    (tar : ∀ᶠ i in atTop,Extensive.tariff (β i) (tame x i) C (Λ i) ≤ 1) :
    ∀ᶠ i in atTop,∀ R : GramM (N i),R.beta=β i → R.p.threshold=tame x i → Ward R → R.path.Bounds R.funds σ C (Λ i) →
      w ≤ R.funds.linear → R.funds.direct ≤ γ → Fair R := by
  obtain ⟨K,hK,hp⟩ := price_le (T:=T) (k:=saltBudget w) (h:=γ) (C:=C)
  set r := 6*(|γ|+C^2/|σ|)+2*C/|σ|
  have hsc := group.colorScale_pos
  have a2 : Tendsto (fun i => (eur N i)^2*tame x i*(4*group.colorScale)) atTop (𝓝 0) := by simpa using (hA 2).mul_const (4*group.colorScale)
  have ev (y : ℝ) := hN.eventually_ge_atTop y
  filter_upwards [P.infl,P.helm,P.bound,hl,hv,tar,hA.shrinks.eventually (ge_mem_nhds one_pos),a2.eventually (ge_mem_nhds one_pos),
    ev 4,ev (69120*(2*K*r/w+1/(4*|σ|))),
    P.rank.eventually_ge_atTop 1] with i ⟨x0,b0,t0,v0⟩ ⟨u0,u1,u4⟩ ⟨bl,bu⟩ hli hvi ti t1 hci n4 nK x1 R hb ht W X hwl hg
  set u := hemp x i with hu
  set t := tame x i with htd
  set B := β i
  set n := eur N i with hn
  have hk0 : 0 < saltBudget w := div_pos hw (by norm_num)
  have hσ := X.width
  have hd := R.funds.quadratic_pos
  have hkink := R.funds.kink
  have xu : x i*u^2=1/16 := printB (x i) x0
  have bu1 : 1/32 ≤ B*u^2 := by nlinarith [mul_le_mul_of_nonneg_right bl (sq_nonneg u)]
  have bu2 : B*u^2 ≤ 1/8 := by nlinarith [mul_le_mul_of_nonneg_right bu (sq_nonneg u)]
  set p := price T (saltBudget w) γ C (((More (N i)).val:ℝ)^4) (x i) with hpp
  have p0 : 0 < p := by
    have h1 := Real.log_nonneg hT
    have h2 := Real.log_nonneg x1
    have h3 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ γ := hd.le.trans hg
    have h5 := hk0.le
    rw [hpp]; unfold price; positivity
  have hpK : p ≤ K*n^4 := hp (N i) (x i) hli
  have hwB : 0 < w*B := mul_pos hw b0
  set s := Real.sqrt (2*p/(w*B)) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s^2=2*p/(w*B) := Real.sq_sqrt (by positivity)
  have s3 : B*(w*s^2)/2=p := by rw [s2]; field_simp
  have s4 : B*s^2=2*p/w := by rw [s2]; field_simp
  have hvt : w/16*vast x i ≤ w*B*t^2/8 := by
    unfold vast; rw [← htd]
    have := mul_le_mul_of_nonneg_right bl (show 0 ≤ w*t^2/8 by positivity)
    linarith
  have st : 2*s ≤ t := by
    refine abs_le_of_sq_le_sq' ?_ t0.le |>.2
    rw [mul_pow,s2]
    have h1 : p ≤ w*B*t^2/8 := hvi.trans hvt
    rw [show (2:ℝ)^2*(2*p/(w*B))=8*p/(w*B) by ring,div_le_iff₀ hwB]; linarith
  have hm : angle R ≤ 2*∫ U,mass (R.path.inChannels R.funds R.p R.beta) s U ∂prior group (More (N i)) := by
    refine margin (T:=T) (k:=saltBudget w) (h:=γ) (x:=x i) (u:=u) W X hC (hb ▸ b0.le) hg hw.le hwl x0 rfl u1 (ht ▸ u4) hk0.le ?_ ?_ hT
      (salt u u0) (by rw [hb,ht]; exact ti) (hb ▸ bu2) s0 (by rw [ht]; linarith) (by rw [hb,s3])
    · rw [hb]; unfold saltBudget; nlinarith [mul_le_mul_of_nonneg_right bu1 hd.le]
    · rw [hb,ht]; unfold saltBudget
      have h1 : B*(R.funds.linear*(4*u)*u) ≤ B*(R.funds.linear*t*u) := by
        have := R.funds.tail_pos; gcongr
      have h2 := mul_le_mul_of_nonneg_right bu1 R.funds.tail_pos.le
      have h3 : B*(R.funds.linear*(4*u)*u)=4*(B*u^2*R.funds.linear) := by ring
      linarith
  have h1 : Λ i*t^2 ≤ 1 := by
    unfold Extensive.tariff at ti
    have : 0 ≤ B*C*(t^3+t^4) := by positivity
    linarith
  exact fair_at (K:=K) (s:=s) hK.le hw hC W X hg (hb ▸ b0.le) s0 (hb ▸ s4.trans_le (by gcongr)) (ht ▸ st) (ht ▸ t1) (ht ▸ hci)
    (ht ▸ h1) n4 nK hm
end YM.CF.Toron
end
