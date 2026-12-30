import YM.CF.Toron.Share
import YM.CF.Fixed.LargeClock

/-!
# Most of the weight has much smaller plaquettes than the threshold allows

The action grows with the largest plaquette. A field with a plaquette larger than `s`
costs at least `β w s²/2`, up to terms of the size of the volume `n⁴`. The total weight is
at least `exp (-C (n⁴ + log β))`. So if `β s²` is a large multiple of `n⁴ + log β`, the fields
with a plaquette larger than `s` carry at most half of the weight.
-/

set_option autoImplicit false
noncomputable section
namespace YM.CF.Toron
open YM YM.CF YM.RG Lattice Wilson SU MeasureTheory Finset
open YM.CF.Fixed YM.CF.Fixed.Extensive YM.CF.Fixed.Pivots YM.CF.Graph YM.CF.Cube YM.CF.Skye YM.CF.Girt PathData
open scoped Matrix.Norms.Frobenius BigOperators

section energy
variable {G : Gauge} {N : Side} {F : Clip} {p : BudgetPoint} {R : PathData G} {a C L k β w u s : ℝ}

/-- A plaquette larger than `s` costs energy. -/
lemma cost_one (X : R.Bounds F a C L) (hw : 0 ≤ w) (h : w ≤ F.linear) (hv : 0 ≤ β) (h0 : 0 ≤ s) (hs : s ≤ p.threshold)
    (U : Config G N) (hU : flags s U≠∅) : β*(w*s^2)-taxY N β p.threshold C L ≤ R.principal F p β U := by
  have hp := F.tail_pos
  have hq := F.quadratic_pos
  have hk := F.kink
  have ht := p.threshold_pos
  have c0 (r : ℝ) (hr : 0 ≤ r) : 0 ≤ clipped F p.threshold r := by unfold clipped; split_ifs <;> positivity
  have he (q : Face (Per N)) : 0 ≤ R.baseTerm F p U q := by
    unfold baseTerm; refine add_nonneg (c0 _ (G.chord_nonneg _)) ?_
    split <;> positivity
  have e1 : w*s^2 ≤ ∑ q,R.baseTerm F p U q := by
    obtain ⟨i,h1⟩ := nonempty_iff_ne_empty.mpr hU
    obtain ⟨j,-,h2⟩ := (flags_spec ..).mp h1
    refine le_trans ?_ (single_le_sum (fun y _ => he y) (mem_univ j))
    have h3 : w*s^2 ≤ clipped F p.threshold (G.chord (faceValue U j)) := by
      set r := G.chord (faceValue U j)
      have hr : s < r := h2
      have k1 : s^2 ≤ r^2 := by gcongr
      unfold clipped; split_ifs with hc
      · nlinarith [mul_le_mul h k1 (sq_nonneg s) hp.le,sq_nonneg r]
      · have k2 : s*s ≤ p.threshold*r := mul_le_mul hs hr.le h0 ht.le
        calc w*s^2=w*(s*s) := by ring
          _ ≤ F.linear*(p.threshold*r) := mul_le_mul h k2 (by positivity) hp.le
          _=_ := by ring
    unfold baseTerm; refine h3.trans (le_add_of_nonneg_right ?_)
    split <;> positivity
  obtain ⟨A,B⟩ := oath X p U
  rw [PathData.principal]; unfold taxY
  have e2 := mul_le_mul_of_nonneg_left (add_le_add e1 (neg_le_of_abs_le A)) hv
  have e3 := neg_le_of_abs_le B
  linarith

lemma cost_all (X : R.Bounds F a C L) (hw : 0 ≤ w) (h : w ≤ F.linear) (hv : 0 ≤ β) (h0 : 0 ≤ s) (hs : s ≤ p.threshold)
    (U : Config G N) (hU : flags s U≠∅) : β*(w*s^2)-taxY N β p.threshold C L ≤ R.inChannels F p β U := by
  have he (c : Signed) := cost_one X hw h hv h0 hs (pull c 0 U)
    (by intro e; exact hU (by rw [← Work.H03.flags_send (U:=U) c 0 s,e]; simp))
  exact ((mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun c _ => he c)) (show 0 ≤ (Fintype.card Signed:ℝ)⁻¹ by positivity))).trans' (by
    have hc : (Fintype.card Signed:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hc])

/-- Half of this cost, together with a bound that is integrable link by link. -/
lemma cost_split (hu : 0 < u) (X : R.Bounds F a C L) (hv : 0 ≤ β) (hk : 0 ≤ k) (h1 : 2*k ≤ β*(F.direct*u^2/2))
    (h2 : 2*k ≤ β*(F.linear*p.threshold*u)) (hw : 0 ≤ w) (h : w ≤ F.linear) (h0 : 0 ≤ s) (hs : s ≤ p.threshold)
    (U : Config G N) (hU : flags s U≠∅) :
    k*totals G U u-(totalTitle N k p.threshold β C L-β*(w*s^2)/2) ≤ R.inChannels F p β U := by
  have e1 := cost_all X hw h hv h0 hs U hU
  have e2 := ownTitle hu X hv h1 h2 (show 0 ≤ 2*k by positivity) U
  unfold totalTitle at e2 ⊢; linarith
end energy

/-- The energy that makes large plaquettes negligible, for volume `V` and coupling `x`. -/
def price (T k h C V x : ℝ) : ℝ :=
  V*(4*Real.log T+(6*k+1)+(12*(h/2+C^2/2)+1))+4*((Module.finrank ℝ group.Mat:ℝ)*(Real.log x/2+(Real.log 4+Real.log 4)))+1

open Filter Function NormedSpace Lattice Finset Cube SU Fock Lat Spire Scroll Peaks Drapes Rush Tulip Pastry Scree Girt Gall Branch Dial
open Skye RG Laic
open Sods Wilson PathData Precision Tree Work.F03
open MeasureTheory Cascade Vale CF.Paige Vault Nova
variable {n : Side} {R : GramM n} {σ C Λ h k w x u T s : ℝ}

lemma past_integrable (X : Ward R) : Integrable (fun U : Pane n => past R U) (prior group (More n)) := by
  obtain ⟨c,hc,w,U⟩ := X.area
  have hm : Envelope (fun U : Pane n => past R U) := pole_w (R.path.inChannels R.funds R.p R.beta) (fun v => Real.exp (-v)) (by fun_prop) (R.path.channels_env U _ _)
  exact hm.integrable _

lemma calm_set (s : ℝ) : MeasurableSet {U : Pane n | flags s U=∅} := calm_m ..

lemma mass_integrable (X : Ward R) (s : ℝ) : Integrable (mass (R.path.inChannels R.funds R.p R.beta) s) (prior group (More n)) :=
  (past_integrable X).indicator (calm_set s)

lemma angle_eq (R : GramM n) : angle R=∫ U,mass (R.path.inChannels R.funds R.p R.beta) R.p.threshold U ∂prior group (More n) :=
  integral_fun_fst (μ:=prior group (More n)) (ν:=Skye.depot n) (mass (R.path.inChannels R.funds R.p R.beta) R.p.threshold) |>.trans (by simp)

/-- Fields with a plaquette larger than `s` carry at most half of the weight, if `β s²` is large
compared with the volume and with the logarithm of the coupling. -/
theorem margin (W : Ward R) (X : R.path.Bounds R.funds σ C Λ) (hC : 0 ≤ C) (hβ : 0 ≤ R.beta) (hh : R.funds.direct ≤ h)
    (hw : 0 ≤ w) (hl : w ≤ R.funds.linear) (hx : 0 < x) (hu : u=(Real.sqrt x)⁻¹/4) (hu1 : u ≤ 1) (h4 : 4*u ≤ R.p.threshold)
    (hk : 0 ≤ k) (h1 : 2*k ≤ R.beta*(R.funds.direct*u^2/2)) (h2 : 2*k ≤ R.beta*(R.funds.linear*R.p.threshold*u))
    (hT : 1 ≤ T) (salt : ∫ U,saltWeight group u k U ∂group.probHaar ≤ T*shellMass group u)
    (tar : tariff R.beta R.p.threshold C Λ ≤ 1) (he : R.beta*u^2 ≤ 1/8) (h0 : 0 ≤ s) (hs : s ≤ R.p.threshold)
    (big : price T k h C (((More n).val:ℝ)^4) x ≤ R.beta*(w*s^2)/2) :
    angle R ≤ 2*∫ U,mass (R.path.inChannels R.funds R.p R.beta) s U ∂prior group (More n) := by
  have hu0 : 0 < u := by rw [hu]; positivity
  set S := R.path.inChannels (n:=More n) R.funds R.p R.beta with hS
  set t := R.p.threshold with ht
  set Z := totalTitle (More n) k t R.beta C Λ-R.beta*(w*s^2)/2 with hZ
  set Z' := stoutY (More n) R.beta (4*u) h t C Λ with hZ'
  have hh0 : 0 ≤ h := R.funds.quadratic_pos.le.trans hh
  have hd := mass_dim (N:=More n) (G:=group) (u:=u) (k:=k) salt
  have hdi := integrable_dim (N:=More n) (G:=group) u k
  have hpt (U : Pane n) : mass S t U ≤ mass S s U+Real.exp Z*diminish u k U := by
    have hdp := dim_eye (N:=More n) (G:=group) u k U
    have m1 : mass S t U ≤ Real.exp (-S U) := by
      by_cases h : flags t U=∅
      · rw [mass_on h]
      · rw [mass_off h]; positivity
    by_cases hU : flags s U=∅
    · rw [mass_on hU]; exact m1.trans (le_add_of_nonneg_right (by positivity))
    · rw [mass_off hU,zero_add]
      exact m1.trans (dim_title u Z k hu0.le hk U (cost_split hu0 X hβ hk h1 h2 hw hl h0 hs U hU))
  have hup : angle R ≤ ∫ U,mass S s U ∂prior group (More n)+upperBook n u T Z := by
    rw [angle_eq]
    refine (integral_mono (mass_integrable W t) ((mass_integrable W s).add (hdi.const_mul _)) hpt).trans ?_
    refine (integral_add (mass_integrable W s) (hdi.const_mul _)).trans_le ?_
    rw [integral_const_mul]; unfold upperBook
    rw [mul_comm ((T*shellMass group u)^_)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le) _
  have hlow : lowerBook n u Z' 0 ≤ angle R := by
    unfold lowerBook; rw [mul_zero,Real.exp_zero,mul_one]
    exact shell_angle W X hu0.le h4 hh hβ hC
  have hlp := lowerBook_pos Z' 0 hu0 hu1 n
  have hc := comparison T 0 u Z Z' hu0 hu1 hT n
  have hb : volumeBand n u T 0 Z Z' ≤ -1 := by
    have e1 : Z'=((More n).val:ℝ)^4*measureGold R.beta h (4*u) C (tariff R.beta t C Λ) := measuredGold ..
    have e2 : measureGold R.beta h (4*u) C (tariff R.beta t C Λ) ≤ 12*(h/2+C^2/2)+1 := by
      unfold measureGold goldY; refine add_le_add ?_ tar
      calc 6*R.beta*(h*(4*u)^2/2+(C*(4*u))^2/2)=96*(R.beta*u^2)*(h/2+C^2/2) := by ring
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ h/2+C^2/2 by positivity)]
    have e3 : totalTitle (More n) k t R.beta C Λ=((More n).val:ℝ)^4*(6*k+tariff R.beta t C Λ) := total_eq ..
    have e4 := compareShell x u hx hu hu1
    have hq : 0 ≤ ((More n).val:ℝ)^4 := by positivity
    unfold volumeBand; rw [e1,hZ,e3]
    unfold price at big
    have e5 := mul_le_mul_of_nonneg_left e2 hq
    have e6 := mul_le_mul_of_nonneg_left tar hq
    nlinarith
  have h3 : upperBook n u T Z ≤ 1/2*angle R := by
    have k1 : upperBook n u T Z ≤ Real.exp (-1)*lowerBook n u Z' 0 :=
      (div_le_iff₀ hlp).mp (hc.trans (Real.exp_le_exp.mpr hb))
    have k2 : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg,one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
    exact k1.trans (mul_le_mul k2 hlow hlp.le (by norm_num))
  linarith

/-- The good fields carry at least an eighth of the weight of the effective action. -/
theorem fair {δ : ℝ} (W : Ward R) (X : R.path.Bounds R.funds σ C Λ) (hβ : 0 ≤ R.beta) (h0 : 0 ≤ s)
    (hs : 2*s ≤ R.p.threshold) (hs1 : 2*s ≤ 1) (hm : angle R ≤ 2*∫ U,mass (R.path.inChannels R.funds R.p R.beta) s U ∂prior group (More n))
    (hc : ((More n).val:ℝ)^2*(group.colorScale*s) ≤ 1/2) (d0 : 0 ≤ δ) (d1 : δ ≤ 1/8) (d2 : 540*(More n).val*δ ≤ 1)
    (d3 : ((More n).val:ℝ)^4*(2*s*(540*(More n).val*δ*(2*s)))*(R.beta*Near.rateOf R.funds σ C+Λ/σ) ≤ 1) {a b : Axis} (hab : a≠b) :
    angle R ≤ 8*∫ V in {V : Orbit n | Good a b δ V.1},dim R V ∂city n := by
  set S := R.path.inChannels (n:=More n) R.funds R.p R.beta with hS
  have e : 2*s/2=s := by ring
  have k := share (S:=S) (t:=2*s) (δ:=δ) (by positivity) hs1 d0 d1 d2 (by rw [e]; exact hc) hab (mass_integrable W _)
    (mass_integrable W _) (fun U hU => by
      have hN := shift_near (by positivity) hs1 hU d0 (d1.trans (by norm_num)) d2 a b
      exact (hN.channels R.path X R.p hs hβ).trans d3)
  rw [e] at k
  have hG := good_measurable (n:=More n) a b δ
  have k2 : ∫ U in {U : Pane n | Good a b δ U},mass S (2*s) U ∂prior group (More n) ≤
      ∫ U in {U : Pane n | Good a b δ U},mass S R.p.threshold U ∂prior group (More n) := by
    refine integral_mono (mass_integrable W _).integrableOn (mass_integrable W _).integrableOn fun U => ?_
    by_cases hU : flags (2*s) U=∅
    · have hU' : flags R.p.threshold U=∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
        obtain ⟨j,h1,h2⟩ := (flags_spec ..).mp hi
        exact Finset.notMem_empty _ (hU ▸ (flags_spec ..).mpr ⟨j,h1,hs.trans_lt h2⟩)
      rw [mass_on hU,mass_on hU']
    · rw [mass_off hU]; exact mass_nonneg _ _ _
  have k3 : ∫ U in {U : Pane n | Good a b δ U},mass S R.p.threshold U ∂prior group (More n)=
      ∫ V in {V : Orbit n | Good a b δ V.1},dim R V ∂city n := by
    have he : MeasurePreserving (Prod.fst : Orbit n→Pane n) (city n) (prior group (More n)) := measurePreserving_fst
    have h1 := setIntegral_map (μ:=city n) (f:=mass S R.p.threshold) hG
      (by rw [he.map_eq]; exact (mass_integrable W _).aestronglyMeasurable) measurable_fst.aemeasurable
    rw [he.map_eq] at h1; exact h1
  linarith
end YM.CF.Toron
end
