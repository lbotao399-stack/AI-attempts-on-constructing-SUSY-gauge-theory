import YM.CF.Toron.Steady
import YM.CF.Mint.Fair
import YM.CF.Vale.Sail
import YM.CF.Nova.Rune
import GaugeFieldConstruction.AcrossStartup

/-!
# Typical fields on a fixed torus

On a torus of fixed side the crude bound of `Toron.margin` loses a logarithm of the coupling. For
the initial action there is a coupling, as large as we like, without this loss: otherwise the
partition function would decrease too much each time the inverse coupling is doubled.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 24000
noncomputable section
namespace YM.CF.Toron
open Filter Function NormedSpace Lattice Finset Cube SU Fock Lat Spire Scroll Peaks Drapes Rush Tulip Pastry Scree Girt Gall Branch Dial
open Skye RG Laic
open Sods Wilson PathData Precision Tree Work.F03
open MeasureTheory Cascade Vale CF.Paige Vault Nova
open Bloch Pressure Hom Reef Next.Free Push.SectorMeasure Next.SectorChange
open YM.CF.Fixed.Pivots YM.CF.Fixed YM.CF.Fixed.Extensive YM.CF.Graph YM.CF.Mint
open scoped Topology

variable {n : Side}

lemma below_share {N : ℕ→Side} {A : ℕ→ℝ} {b : ℝ} (l : ℝ) (hN : Tendsto (eur N) atTop atTop) (hA : Aqua (eur N) A) (hb : 0 < b) :
    ∀ᶠ i in atTop,A i < goodShare b l (N i)/4 := by
  filter_upwards [under_share (l:=l) hN (hA.fed (Gray.coef hN 2) hN) hb] with i h
  have := goodShare_pos (l:=l) hb (N i)
  linarith

def weigh (c : Clip) (x : ℝ) (U : Pane n) : ℝ := Real.exp (-(x*basicP c U))

lemma weigh_c (c : Clip) (x : ℝ) : Continuous (weigh (n:=n) c x) :=
  Real.continuous_exp.comp (Continuous.mul continuous_const (ren_c c)).neg

lemma weigh_i (c : Clip) (x : ℝ) : Integrable (weigh (n:=n) c x) (prior group (More n)) :=
  (weigh_c c x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The partition function of the initial action without a restriction on the plaquettes. -/
def total (c : Clip) (n : Side) (x : ℝ) : ℝ := ∫ U : Pane n,weigh c x U ∂prior group (More n)

/-- If large plaquettes carry most of the weight, then the partition function is much smaller than
at half the inverse coupling. -/
lemma halve {c : Clip} (hc : c.direct ≤ 1) {x : ℝ} (hx : 0 ≤ x) (b : BudgetPoint) {G : ℝ}
    (hG : ∫ U : Pane n in {U | flags b.threshold U=∅},weigh c x U ∂prior group (More n) ≤ G)
    (h : G ≤ ∫ U : Pane n in {U | flags b.threshold U=∅}ᶜ,weigh c x U ∂prior group (More n)) :
    total c n x ≤ 2*Real.exp (-(x*(c.linear*b.threshold^2)/2))*total c n (x/2) := by
  have h1 : ∫ U : Pane n in {U | flags b.threshold U=∅}ᶜ,weigh c x U ∂prior group (More n) ≤
      Real.exp (-(x*(c.linear*b.threshold^2)/2))*total c n (x/2) := by
    unfold total; rw [← integral_const_mul]
    refine le_trans (setIntegral_mono_on (weigh_i c x).integrableOn ((weigh_i c (x/2)).const_mul _).integrableOn (calm_m ..).compl fun U hU => ?_)
      (setIntegral_le_integral ((weigh_i c (x/2)).const_mul _) (Eventually.of_forall fun U => by unfold weigh; positivity))
    unfold weigh; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (SatinBatches.flag_energy c hc U b hU) hx
    linarith
  have h2 := integral_add_compl (s:={U : Pane n | flags b.threshold U=∅}) (calm_m ..) (weigh_i (n:=n) c x)
  unfold total at *; linarith

/-- A decreasing sequence that loses more than a factor per step than a power allows is impossible. -/
lemma no_collapse {a : ℕ→ℝ} {ρ q A C : ℝ} (hC : 0 < C) (hq : 0 < q) (hρ : 0 ≤ ρ) (h : ρ < q) (h1 : ∀ k,a (k+1) ≤ ρ*a k) (h2 : ∀ k,C*q^k ≤ a k)
    (hA : a 0 ≤ A) : False := by
  have h3 (k : ℕ) : a k ≤ ρ^k*A := by
    induction k with
    | zero => simpa using hA
    | succ k ih => exact (h1 k).trans ((mul_le_mul_of_nonneg_left ih hρ).trans_eq (by ring))
  have h4 : Tendsto (fun k : ℕ => (ρ/q)^k*A) atTop (𝓝 (0*A)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hq).2 h)).mul_const A
  rw [zero_mul] at h4
  obtain ⟨k,hk⟩ := (h4.eventually (gt_mem_nhds hC)).exists
  have h5 := (h2 k).trans (h3 k)
  rw [div_pow,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hk
  linarith

variable {K : Teller group} {P : RG.Patch} {R : ChartRatio group} {W : Postal} (A : Gold K P R W)

lemma launch_mass (d : K.top.clip.direct ≤ 1) (q : BudgetPoint) (x : ℝ) {s : ℝ} (hs : s ≤ q.threshold) :
    mass ((A.path 0).inChannels K.top.clip q x) s={U : Pane n | flags s U=∅}.indicator (weigh K.top.clip x) := by
  funext U
  by_cases hU : flags s U=∅
  · have hU' : flags q.threshold U=∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
      obtain ⟨j,h1,h2⟩ := (flags_spec ..).mp hi
      exact Finset.notMem_empty _ (hU ▸ (flags_spec ..).mpr ⟨j,h1,hs.trans_lt h2⟩)
    rw [mass_on hU,Set.indicator_of_mem (show U ∈ _ from hU)]
    have := plainB K.top.clip d q x U hU'
    unfold weigh; rw [← this,A.born]
  · rw [mass_off hU,Set.indicator_of_notMem (show U ∉ _ from hU)]

lemma launch_angle (d : K.top.clip.direct ≤ 1) (q : BudgetPoint) (x : ℝ) :
    angle (launch A x q n)=∫ U : Pane n in {U | flags q.threshold U=∅},weigh K.top.clip x U ∂prior group (More n) := by
  rw [angle_eq]
  exact (congrArg (fun f => ∫ U : Pane n,f U ∂prior group (More n)) (launch_mass A d q x le_rfl)).trans (integral_indicator (calm_m ..))

lemma cotree_le : (cotree (More n)).card ≤ 64*n.val^4 := by
  refine (Finset.card_le_univ _).trans ?_
  rw [show Fintype.card (Link (More n))=Fintype.card (Site (More n))*Fintype.card Axis from Fintype.card_prod ..,site_card]
  unfold More; simp; ring_nf; exact le_rfl

/-- A coupling as weak as we like for which the typical field strength is `N²` times the natural one. -/
theorem settle (d : K.top.clip.direct ≤ 1) (Q : ℝ→BudgetPoint) (X0 : ℝ) (hQ : ∀ x ≥ X0,0 < x → (Q x).threshold=temp x) (N : Side) :
    let w := K.top.clip.linear; let k : ℝ := 32*(Module.finrank ℝ group.Mat:ℝ)+1
    ∃ x ≥ X0,1 ≤ x ∧ 8*k*(N.val:ℝ)^4 ≤ w*(x*temp x^2) ∧ angle (launch A x (Q x) N) ≤
      2*∫ U,mass ((A.path 0).inChannels K.top.clip (Q x) x) (Real.sqrt (2*k*(N.val:ℝ)^4/(w*x))) U ∂prior group (More N) := by
  intro w k
  by_contra! H
  set D := Module.finrank ℝ group.Mat
  have hw : 0 < w := K.top.clip.tail_pos
  have hk : 1 ≤ k := le_add_of_nonneg_left (by positivity)
  have n1 : (1:ℝ) ≤ (N.val:ℝ)^4 := one_le_pow₀ (by exact_mod_cast N.property)
  let g : ℕ→ℝ := fun i => 2^i
  have hg : Tendsto g atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have PH : RangeH g g (1/2) 2 := ⟨by norm_num,by norm_num,hg,(hg.eventually_ge_atTop 0).mono fun i h => ⟨by linarith,by linarith⟩⟩
  have hC : 0 ≤ K.top.paths := by
    have h : Nonempty PlaqAxes := ⟨⟨(0,1),by decide⟩⟩
    obtain ⟨b,h,v⟩ := (A.mood 0).rows h.some; exact le_trans (tsum_nonneg b) v
  obtain ⟨k0,hk0⟩ := eventually_atTop.mp ((hg.eventually_ge_atTop X0).and (PH.helm.and (PH.infl.and
    (((income K.top.paths W.bar PH).eventually (ge_mem_nhds one_pos)).and
      ((vital hg).eventually_ge_atTop (8*k*(N.val:ℝ)^4/w))))))
  set c := K.top.clip
  set m := (cotree (More N)).card
  set Z0 := ((More N).val:ℝ)^4*(12*(c.direct/2+K.top.paths^2/2)+1)
  have g1 (i : ℕ) : 1 ≤ g i := one_le_pow₀ (by norm_num)
  have low (i : ℕ) (hi : k0 ≤ i) : ((Real.sqrt (g i))⁻¹/4/4)^(D*m)*Real.exp (-Z0) ≤ total c N (g i) := by
    obtain ⟨a1,⟨u0,u1,u4⟩,⟨x0,_,t0,_⟩,a4,_⟩ := hk0 i hi
    have ht := hQ (g i) a1 x0
    have h1 := shell_angle (N:=N) (P:=launch A (g i) (Q (g i)) N) (u:=hemp g i) (h:=c.direct) (wing_h A _ _) (A.mood 0) u0.le
      (show 4*hemp g i ≤ (Q (g i)).threshold by rw [ht]; exact u4) le_rfl x0.le hC
    have h2 : angle (launch A (g i) (Q (g i)) N) ≤ total c N (g i) := by
      rw [launch_angle A d]
      exact setIntegral_le_integral (weigh_i c _) (Eventually.of_forall fun U => (Real.exp_pos _).le)
    refine le_trans ?_ (h1.trans h2)
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le (pow_nonneg (shellMass_pos group u0 u1).le _)
    · rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (group.shell_ge (hemp g i) u0 u1) _
    · change stoutY (More N) (g i) (4*hemp g i) c.direct (Q (g i)).threshold K.top.paths W.bar ≤ _
      rw [measuredGold,ht]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold measureGold goldY; refine add_le_add ?_ a4
      have e := printB (g i) x0
      change g i*(hemp g i)^2=1/16 at e
      calc 6*g i*(c.direct*(4*hemp g i)^2/2+(K.top.paths*(4*hemp g i))^2/2)=96*(g i*(hemp g i)^2)*(c.direct/2+K.top.paths^2/2) := by ring
        _ ≤ _ := by rw [e]; have := c.quadratic_pos; nlinarith [show 0 ≤ c.direct/2+K.top.paths^2/2 by positivity]
  have step (i : ℕ) (hi : k0 ≤ i) : total c N (g (i+1)) ≤ 2*Real.exp (-(k*(N.val:ℝ)^4))*total c N (g i) := by
    obtain ⟨a1,_,⟨x0,_,t0,_⟩,_,a5⟩ := hk0 (i+1) (by omega)
    set x := g (i+1)
    have ht := hQ x a1 x0
    have b1 : 8*k*(N.val:ℝ)^4 ≤ w*(x*temp x^2) := by
      have := (div_le_iff₀ hw).1 a5; unfold vast at this; linarith
    have h1 := H x a1 (g1 _) b1
    set s := Real.sqrt (2*k*(N.val:ℝ)^4/(w*x))
    have s0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have s2 : s^2=2*k*(N.val:ℝ)^4/(w*x) := Real.sq_sqrt (by positivity)
    have st : s ≤ (Q x).threshold := by
      rw [ht]; refine (abs_le_of_sq_le_sq' ?_ t0.le).2
      rw [s2,div_le_iff₀ (by positivity)]
      have : 0 ≤ k*(N.val:ℝ)^4 := by positivity
      change _ ≤ temp x^2*(w*x); linarith
    let b : BudgetPoint := {Q x with threshold := s, threshold_pos := s0, threshold_le := st.trans (Q x).threshold_le}
    have e0 : ∫ U : Pane N,{U : Pane N | flags s U=∅}.indicator (weigh c x) U ∂prior group (More N)=∫ U : Pane N in {U | flags s U=∅},weigh c x U ∂prior group (More N) := integral_indicator (calm_m ..)
    rw [launch_mass A d (Q x) x st,e0,launch_angle A d] at h1
    have h2 := integral_add_compl (s:={U : Pane N | flags s U=∅}) (calm_m ..) (weigh_i (n:=N) c x)
    have h3 : ∫ U : Pane N in {U | flags (Q x).threshold U=∅},weigh c x U ∂prior group (More N) ≤ total c N x :=
      setIntegral_le_integral (weigh_i c _) (Eventually.of_forall fun U => (Real.exp_pos _).le)
    have h4 := halve (n:=N) d x0.le b le_rfl (by change ∫ U : Pane N in {U | flags s U=∅},weigh c x U ∂prior group (More N) ≤ ∫ U : Pane N in {U | flags s U=∅}ᶜ,weigh c x U ∂prior group (More N); unfold total at h3; linarith)
    have e1 : x*(c.linear*b.threshold^2)/2=k*(N.val:ℝ)^4 := by
      change x*(w*s^2)/2=_; rw [s2]; field_simp
    have e2 : x/2=g i := by change (2:ℝ)^(i+1)/2=2^i; rw [pow_succ]; ring
    rwa [e1,e2] at h4
  have hq : (0:ℝ) < ((Real.sqrt 2)⁻¹)^(D*m) := by positivity
  refine no_collapse (a:=fun i => total c N (g (k0+i))) (ρ:=2*Real.exp (-(k*(N.val:ℝ)^4))) (q:=((Real.sqrt 2)⁻¹)^(D*m))
    (C:=((Real.sqrt (g k0))⁻¹/4/4)^(D*m)*Real.exp (-Z0)) (by have := g1 k0; positivity) hq (by positivity) ?_ (fun i => step (k0+i) (Nat.le_add_right _ _)) (fun i => ?_) le_rfl
  · have m1 : m ≤ 64*N.val^4 := cotree_le
    have m2 : D*m ≤ 2*(32*D*N.val^4) := by nlinarith [Nat.mul_le_mul_left D m1]
    have r1 : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
    refine lt_of_lt_of_le ?_ (pow_le_pow_of_le_one (by positivity) r1 m2)
    rw [pow_mul,inv_pow,Real.sq_sqrt (by norm_num)]
    have e1 : Real.exp (-(k*(N.val:ℝ)^4))=Real.exp (-1)^(32*D*N.val^4)*Real.exp (-(N.val:ℝ)^4) := by
      rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; push_cast; ring
    have e2 : Real.exp (-1) < 1/2 := by
      rw [Real.exp_neg,one_div]; exact inv_strictAnti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
    have e3 : Real.exp (-(N.val:ℝ)^4) < 1/2 := (Real.exp_le_exp.mpr (neg_le_neg n1)).trans_lt e2
    have e4 : Real.exp (-1)^(32*D*N.val^4) ≤ (2⁻¹:ℝ)^(32*D*N.val^4) := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) _
    rw [e1]
    have := Real.exp_pos (-(N.val:ℝ)^4)
    have p0 : (0:ℝ) < (2⁻¹:ℝ)^(32*D*N.val^4) := by positivity
    calc _ ≤ 2*((2⁻¹:ℝ)^(32*D*N.val^4)*Real.exp (-(N.val:ℝ)^4)) := by gcongr
      _ < _ := by nlinarith
  · have e : (Real.sqrt (g (k0+i)))⁻¹=(Real.sqrt (g k0))⁻¹*((Real.sqrt 2)⁻¹)^i := by
      change (Real.sqrt (2^(k0+i)))⁻¹=(Real.sqrt (2^k0))⁻¹*_
      rw [pow_add,Real.sqrt_mul (by positivity),mul_inv,inv_pow]; congr 2
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num),mul_comm]
    refine le_trans (le_of_eq ?_) (low (k0+i) (Nat.le_add_right _ _))
    rw [e,← pow_mul,mul_comm (D*m) i,pow_mul]
    rw [show (Real.sqrt (g k0))⁻¹*((Real.sqrt 2)⁻¹)^i/4/4=((Real.sqrt (g k0))⁻¹/4/4)*((Real.sqrt 2)⁻¹)^i by ring,mul_pow]; ring

/-- On every large torus the good fields keep their share for couplings as weak as we like. -/
theorem calm_choice (d : K.top.clip.direct ≤ 1) : ∃ n0 : ℕ,∀ N : Side,n0 ≤ N.val → ∀ (q : BudgetPoint) (X0 : ℝ),
    ∃ (x : ℝ) (h1 : 0 < x) (h2 : temp x ≤ q.threshold),X0 ≤ x ∧
      Fair (launch A x {q with threshold := temp x, threshold_pos := Work.E09.temp_pos h1, threshold_le := h2.trans q.threshold_le} N) := by
  set w := K.top.clip.linear
  set k : ℝ := 32*(Module.finrank ℝ group.Mat:ℝ)+1
  have hw : 0 < w := K.top.clip.tail_pos
  have hk : 0 < k := by positivity
  have hC : 0 ≤ K.top.paths := by
    have h : Nonempty PlaqAxes := ⟨⟨(0,1),by decide⟩⟩
    obtain ⟨b,h,v⟩ := (A.mood 0).rows h.some; exact le_trans (tsum_nonneg b) v
  obtain ⟨m,hm⟩ := exists_nat_ge (69120*(2*k*(6*(|K.top.clip.direct|+K.top.paths^2/|K.top.width|)+2*K.top.paths/|K.top.width|)/w+1/(4*|K.top.width|)))
  refine ⟨m+4,fun N hN q X0 => ?_⟩
  have t0 : Tendsto temp atTop (𝓝 0) := by simpa using Work.E09.radiusB_temp 0
  have t1 : Tendsto (fun x => (N.val:ℝ)^2*temp x*(4*group.colorScale)) atTop (𝓝 0) := by simpa using (t0.const_mul ((N.val:ℝ)^2)).mul_const (4*group.colorScale)
  have t2 : Tendsto (fun x => W.bar*temp x^2) atTop (𝓝 0) := by simpa using (t0.pow 2).const_mul W.bar
  obtain ⟨X1,hX⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and ((t0.eventually (ge_mem_nhds q.threshold_pos)).and
    ((t0.eventually (ge_mem_nhds one_pos)).and ((t1.eventually (ge_mem_nhds one_pos)).and (t2.eventually (ge_mem_nhds one_pos))))))
  let Q : ℝ→BudgetPoint := fun x => if h : 0 < x ∧ temp x ≤ q.threshold then
    {q with threshold := temp x, threshold_pos := Work.E09.temp_pos h.1, threshold_le := h.2.trans q.threshold_le} else q
  have hQ (x : ℝ) (h1 : 0 < x) (h2 : temp x ≤ q.threshold) :
      Q x={q with threshold := temp x, threshold_pos := Work.E09.temp_pos h1, threshold_le := h2.trans q.threshold_le} := dif_pos ⟨h1,h2⟩
  obtain ⟨x,x0,x1,b,h⟩ := settle A d Q (max X0 X1) (fun x hx h1 => by rw [hQ x h1 (hX x ((le_max_right _ _).trans hx)).2.1]) N
  obtain ⟨p0,p1,p2,p3,p4⟩ := hX x ((le_max_right _ _).trans x0)
  refine ⟨x,p0,p1,(le_max_left _ _).trans x0,?_⟩
  rw [← hQ x p0 p1]
  have e : (Q x).threshold=temp x := by rw [hQ x p0 p1]
  have n4 : ((m+4:ℕ):ℝ) ≤ N.val := Nat.cast_le.mpr hN
  push_cast at n4
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have s2 : Real.sqrt (2*k*(N.val:ℝ)^4/(w*x))^2=2*k*(N.val:ℝ)^4/(w*x) := Real.sq_sqrt (by positivity)
  refine fair_at (R:=launch A x (Q x) N) (K:=k) (w:=w) (γ:=K.top.clip.direct) hk.le hw hC (wing_h A _ _) (A.mood 0) le_rfl p0.le (Real.sqrt_nonneg _) ?_ ?_
    (e ▸ p2) (by change (N.val:ℝ)^2*(Q x).threshold*_ ≤ 1; rw [e]; exact p3) (by change W.bar*(Q x).threshold^2 ≤ 1; rw [e]; exact p4) (by linarith) (by linarith) h
  · change x*_ ≤ _; rw [s2]; apply le_of_eq; field_simp
  · change _ ≤ (Q x).threshold; rw [e]
    refine (abs_le_of_sq_le_sq' ?_ (Work.E09.temp_pos p0).le).2
    rw [mul_pow,s2,← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
end YM.CF.Toron
end
