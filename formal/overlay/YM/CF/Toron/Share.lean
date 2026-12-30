import YM.CF.Toron.Shift
import YM.RG.Masks
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Backgrounds near the harmful one carry only part of the weight

A flat background is harmful if the Wilson lines in all directions have trace zero. We call
a gauge field good if the Wilson line in one of two fixed directions has trace at least `δ`.
The map `shift` sends every field with small plaquettes that is not good to a good one. It
preserves the Haar measure and changes the action by at most one. Hence the good
fields carry at least a quarter of the weight of the fields with small plaquettes.
-/

set_option autoImplicit false
noncomputable section
namespace YM.CF.Toron
open YM YM.RG Lattice Wilson SU MeasureTheory
open scoped Matrix.Norms.Frobenius BigOperators
variable {n : Side}

/-- Half the trace of an element of `SU(2)`. -/
def half (u : E) : ℝ := (fund u 0 0).re
lemma half_trace (u : E) : (fund u).trace=((2*half u:ℝ):ℂ) := by
  rw [Matrix.trace_fin_two,(corner u).1]; apply Complex.ext <;> simp [half]; ring
lemma half_conj (g u : E) : half (g*u*g⁻¹)=half u := by
  have h : (fund (g*u*g⁻¹)).trace=(fund u).trace := by
    rw [fund_mul,Matrix.trace_mul_comm,← fund_mul]; congr 2; group
  rw [half_trace,half_trace] at h
  have := Complex.ofReal_injective h; linarith
lemma half_sub (u v : E) : |half u-half v| ≤ far u v := by
  have := (Complex.abs_re_le_norm ((fund u-fund v) 0 0)).trans (entry_le _ 0 0)
  simpa [half,far] using this
lemma half_cont : Continuous half := Complex.continuous_re.comp ((continuous_apply_apply 0 0).comp fund_cont)

/-- The real inequality behind `half_turn`. The vectors are the axes of the two elements. -/
lemma axes {δ p p1 p2 p3 q q1 q2 q3 : ℝ} (h1 : δ ≤ 1/8) (lH : p^2+p1^2+p2^2+p3^2=1) (lK : q^2+q1^2+q2^2+q3^2=1)
    (hp : |p|<δ/2) (hq : |q|<δ/2) (d1 : |p1*q3-p3*q1| ≤ 1/4) (d2 : |p1*q2-p2*q1| ≤ 1/4) (d3 : |p2*q3-p3*q2| ≤ 1/4) :
    δ ≤ |p-2*δ*(p1*q1+p2*q2+p3*q3)| := by
  have h0 : 0<δ := by linarith [abs_nonneg p]
  have e1 := sq_le_sq' (abs_le.mp d1).1 (abs_le.mp d1).2
  have e2 := sq_le_sq' (abs_le.mp d2).1 (abs_le.mp d2).2
  have e3 := sq_le_sq' (abs_le.mp d3).1 (abs_le.mp d3).2
  have hb : δ/2 ≤ 1/16 := by linarith
  have hp8 := sq_le_sq' (abs_le.mp (hp.le.trans hb)).1 (abs_le.mp (hp.le.trans hb)).2
  have hq8 := sq_le_sq' (abs_le.mp (hq.le.trans hb)).1 (abs_le.mp (hq.le.trans hb)).2
  set s := p1*q1+p2*q2+p3*q3 with hs
  have lag : s^2=(1-p^2)*(1-q^2)-((p1*q3-p3*q1)^2+(p1*q2-p2*q1)^2+(p2*q3-p3*q2)^2) := by
    rw [show 1-p^2=p1^2+p2^2+p3^2 by linarith,show 1-q^2=q1^2+q2^2+q3^2 by linarith,hs]; ring
  have s1 : (3/4:ℝ)^2 ≤ s^2 := by
    rw [lag]; nlinarith [mul_nonneg (show 0 ≤ (1/16)^2-p^2 by linarith) (show 0 ≤ (1/16)^2-q^2 by linarith)]
  have s2 : 3/4 ≤ |s| := by
    have := sq_le_sq.mp s1; rwa [abs_of_pos (by norm_num : (0:ℝ)<3/4)] at this
  have := abs_sub_abs_le_abs_sub (2*δ*s) p
  rw [abs_sub_comm] at this
  rw [abs_mul,abs_of_pos (by linarith : (0:ℝ)<2*δ)] at this
  nlinarith

lemma prod_diag (H K : E) : fund (H*K) 0 0=fund H 0 0*fund K 0 0-fund H 0 1*star (fund K 0 1) := by
  rw [fund_mul,Matrix.mul_apply,Fin.sum_univ_two,(corner K).2]; ring
lemma prod_side (H K : E) : fund (H*K) 0 1=fund H 0 0*fund K 0 1+fund H 0 1*star (fund K 0 0) := by
  rw [fund_mul,Matrix.mul_apply,Fin.sum_univ_two,(corner K).1]
lemma turn_half (δ : ℝ) (H K : E) : half (turn δ K*H)=(Real.sqrt (Toron.size δ K))⁻¹*((fund H 0 0).re-2*δ*
    ((fund H 0 0).im*(fund K 0 0).im+(fund H 0 1).re*(fund K 0 1).re+(fund H 0 1).im*(fund K 0 1).im)) := by
  have r0 : raw δ K 0 0=1+(δ:ℂ)*(fund K 0 0-star (fund K 0 0)) := by simp [raw,Matrix.star_apply]
  have r1 : raw δ K 0 1=(δ:ℂ)*(fund K 0 1+fund K 0 1) := by
    simp only [raw,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.star_apply,(corner K).2]; simp
  unfold half
  rw [fund_mul,turn_fund,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]; congr 1
  rw [Matrix.mul_apply,Fin.sum_univ_two,(corner H).2,r0,r1]
  simp [Complex.mul_re,Complex.mul_im]; ring

/-- Two elements of trace nearly zero that nearly commute are nearly equal up to sign. Hence a
small rotation about the axis of one of them moves the trace of the other. -/
theorem half_turn {δ : ℝ} (h1 : δ ≤ 1/8) (H K : E) (hH : |half H|<δ/2) (hK : |half K|<δ/2)
    (hc : far (H*K) (K*H) ≤ 1/2) : δ/2 ≤ |half (turn δ K*H)| := by
  have h0 : 0<δ := by linarith [abs_nonneg (half H)]
  have c1 := (Complex.abs_re_le_norm ((fund (H*K)-fund (K*H)) 0 1)).trans ((entry_le _ 0 1).trans hc)
  have c2 := (Complex.abs_im_le_norm ((fund (H*K)-fund (K*H)) 0 1)).trans ((entry_le _ 0 1).trans hc)
  have c3 := (Complex.abs_im_le_norm ((fund (H*K)-fund (K*H)) 0 0)).trans ((entry_le _ 0 0).trans hc)
  rw [Matrix.sub_apply,prod_side,prod_side] at c1 c2
  rw [Matrix.sub_apply,prod_diag,prod_diag] at c3
  have lH := length H
  have lK := length K
  rw [Complex.normSq_apply,Complex.normSq_apply] at lH lK
  rw [turn_half]
  unfold half at hH hK
  generalize fund H 0 0=u at *
  generalize fund H 0 1=v at *
  generalize fund K 0 0=x at *
  generalize fund K 0 1=y at *
  simp only [Complex.star_def,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im] at c1 c2 c3
  have d1 : |u.im*y.im-v.im*x.im| ≤ 1/4 := by
    rw [abs_le] at c1 ⊢; constructor <;> linarith [c1.1,c1.2]
  have d2 : |u.im*y.re-v.re*x.im| ≤ 1/4 := by
    rw [abs_le] at c2 ⊢; constructor <;> linarith [c2.1,c2.2]
  have d3 : |v.re*y.im-v.im*y.re| ≤ 1/4 := by
    rw [abs_le] at c3 ⊢; constructor <;> linarith [c3.1,c3.2]
  have m := axes h1 (show u.re^2+u.im^2+v.re^2+v.im^2=1 by linarith) (show x.re^2+x.im^2+y.re^2+y.im^2=1 by linarith) hH hK d1 d2 d3
  have r1 : Toron.size δ K ≤ 2^2 := by
    unfold Toron.size; rw [spread_trace]
    have : δ^2 ≤ 1/64 := by nlinarith
    nlinarith [sq_nonneg (fund K 0 0).re,sq_nonneg δ,mul_nonneg (sq_nonneg δ) (sq_nonneg (fund K 0 0).re)]
  have b : 0<Real.sqrt (Toron.size δ K) := Real.sqrt_pos.mpr (zero_lt_one.trans_le (size_one δ K))
  have r2 : (1/2:ℝ) ≤ (Real.sqrt (Toron.size δ K))⁻¹ := by
    have a : Real.sqrt (Toron.size δ K) ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt r1
    rw [show (1/2:ℝ)=2⁻¹ by norm_num]; exact inv_anti₀ b a
  rw [abs_mul,abs_of_pos (inv_pos.mpr b)]
  calc δ/2=1/2*δ := by ring
    _ ≤ _ := mul_le_mul r2 m h0.le (inv_pos.mpr b).le

/-! ## The Wilson lines of the shifted field -/

lemma ring_walk {U : Config group n} {θ : ℝ} (h : Flat U θ) (b : Axis) (w : Walk) (x : Site n) :
    far (travel U x w*ring b U (stop x w)) (ring b U x*travel U x w) ≤ w.length*(n.val*θ) := by
  induction w generalizing x with
  | nil => simp [travel,stop]
  | cons d w ih =>
    rw [travel,stop,List.length_cons]
    have k1 := ih (x+d.vec)
    have k2 := ring_near h b d x
    rw [← far.right _ _ (d.read U x),inv_mul_cancel_right] at k2
    have t := far.tri (d.read U x*(travel U (x+d.vec) w*ring b U (stop (x+d.vec) w)))
      (d.read U x*(ring b U (x+d.vec)*travel U (x+d.vec) w)) (ring b U x*d.read U x*travel U (x+d.vec) w)
    rw [far.left,← mul_assoc (d.read U x) (ring b U (x+d.vec)),far.right] at t
    simp only [mul_assoc] at t k2 ⊢
    push_cast; linarith

lemma stop_straight (a : Axis) (k : ℕ) (x : Site n) : stop x (straight a k)=x+k • step a := by
  induction k generalizing x with
  | zero => simp [stop]
  | succ k ih => rw [straight,List.replicate_succ,stop,ih,Step.vec_pos,succ_nsmul]; abel
lemma rings_commute {U : Config group n} {θ : ℝ} (h : Flat U θ) (a b : Axis) (x : Site n) :
    far (ring a U x*ring b U x) (ring b U x*ring a U x) ≤ (n.val:ℝ)^2*θ := by
  have k := ring_walk h b (straight a n.val) x
  rw [stop_straight,round,List.length_replicate] at k
  exact k.trans_eq (by ring)

lemma shift_line (a b : Axis) (δ : ℝ) (U : Config group n) (k j : ℕ) (hj : 0<j) (h : j+k ≤ n.val) :
    travel (shift a b δ U) (j • step a) (straight a k)=travel U (j • step a) (straight a k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have e : (j • step a : Site n)+step a=(j+1) • step a := (succ_nsmul _ _).symm
    rw [straight,List.replicate_succ,travel,travel,Step.pos_read,Step.pos_read,Step.vec_pos,e,ih (j+1) (by omega) (by omega)]
    congr 1
    refine if_neg fun hs => ?_
    have h2 : ((j:ℕ):ZMod n.val)=0 := by have := hs.2; simpa [step] using this
    have := Nat.le_of_dvd hj ((ZMod.natCast_eq_zero_iff _ _).mp h2)
    omega
lemma shift_ring (a b : Axis) (δ : ℝ) (U : Config group n) : ring a (shift a b δ U) 0=turn δ (ring b U 0)*ring a U 0 := by
  have hn : 0<n.val := n.property
  obtain ⟨m,hm⟩ : ∃ m,n.val=m+1 := ⟨n.val-1,by omega⟩
  have e (W : Config group n) : ring a W 0=W (0,a)*travel W (step a) (straight a m) := by
    unfold ring
    rw [show straight a n.val=posDir a::straight a m from (congrArg (straight a) hm).trans List.replicate_succ,travel,
      Step.pos_read,Step.vec_pos,zero_add]
  have k := shift_line a b δ U m 1 one_pos (by omega)
  rw [one_nsmul] at k
  rw [e,e,k,shift_at,← mul_assoc]; congr 2
  unfold factor; rw [if_pos (by rfl)]

/-- One of two Wilson lines has trace at least `δ` in absolute value. -/
def Good (a b : Axis) (δ : ℝ) (U : Config group n) : Prop := δ/2 ≤ |half (ring a U 0)| ∨ δ/2 ≤ |half (ring b U 0)|

theorem shift_good {U : Config group n} {θ δ : ℝ} (h : Flat U θ) (a b : Axis) (h1 : δ ≤ 1/8) (hθ : (n.val:ℝ)^2*θ ≤ 1/2)
    (hg : ¬Good a b δ U) : Good a b δ (shift a b δ U) := by
  unfold Good at hg; push Not at hg
  left; rw [shift_ring]
  exact half_turn h1 _ _ hg.1 hg.2 ((rings_commute h a b 0).trans hθ)

/-! ## Weights -/
private lemma half_pos_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ t/2 := by linarith

lemma oriented_price {R K : Type*} [AddCommGroup R] [One R] [Group K] (price : K → ℝ) (U : Links R K) {t : ℝ}
    (hi : ∀ k, price k⁻¹=price k) (hc : ∀ k g, price (g*k*g⁻¹)=price k) (h1 : price 1 ≤ t)
    (hf : ∀ p : Face R, price (faceValue U p) ≤ t) (x : Four R) (c d : Step) : price (travel U x (oriented c d)) ≤ t := by
  rw [price_shift_pos price U hi hc]
  generalize atFace x c d=y
  rcases lt_trichotomy c.dir d.dir with k|k|k
  · exact hf (y,⟨(c.dir,d.dir),k⟩)
  · rw [k,show square d.dir d.dir=oriented (posDir d.dir) (posDir d.dir) from rfl,oriented_value,mul_inv_cancel]; exact h1
  · have := hf (y,⟨(d.dir,c.dir),k⟩)
    rw [← hi] at this
    rw [show square c.dir d.dir=oriented (posDir c.dir) (posDir d.dir) from rfl,oriented_swap]; exact this

lemma face_small {G : Gauge} {U : Config G n} {t : ℝ} (h : flags t U=∅) (p : Face (Per n)) : G.chord (faceValue U p) ≤ t := by
  by_contra hp
  have : p.1∈flags t U := (flags_spec _ _ _).mpr ⟨p,by simp [touched,square,visits],not_le.mp hp⟩
  rw [h] at this; simp at this
lemma oriented_chord {U : Config group n} {t : ℝ} (ht : 0 ≤ t) (h : flags t U=∅) (x : Site n) (c d : Step) :
    group.chord (travel U x (oriented c d)) ≤ t :=
  oriented_price group.chord U group.chord_inv (fun k g => group.chord_conj g k) (group.chord_one.trans_le ht) (face_small h) x c d

lemma flat_of {U : Config group n} {t : ℝ} (ht : 0 ≤ t) (h : flags t U=∅) : Flat U (group.colorScale*t) := fun x c d => by
  have k := oriented_chord ht h x c d
  have k2 : far (travel U x (oriented c d)) 1/group.colorScale ≤ t := k
  rw [mul_comm]; exact (div_le_iff₀ group.colorScale_pos).mp k2

/-- The shifted field is close to the original one, in the sense needed for the action. -/
theorem shift_near {U : Config group n} {t δ : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (h : flags (t/2) U=∅) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) (hs : 540*n.val*δ ≤ 1) (a b : Axis) : Near U (shift a b δ U) (540*n.val*δ*t) t := by
  have hn : (1:ℝ) ≤ n.val := by exact_mod_cast n.property
  have hc := group.colorScale_pos
  have hf := flat_of (half_pos_nonneg ht) h
  have hcell (x : Site n) (c d : Step) := cell_near h0 h1 a b hf (mul_nonneg hc.le (half_pos_nonneg ht)) x c d
  have hp : 0 ≤ 540*n.val*δ := by positivity
  have hleft (x : Site n) (c d : Step) := oriented_chord (half_pos_nonneg ht) h x c d
  refine ⟨mul_nonneg hp ht,ht,ht1,fun x w => ?_,fun x c d => ?_,fun x c d => (hleft x c d).trans (by linarith),fun x c d => ?_⟩
  · have k := walk_near (U:=U) h0 h1 a b x w
    rw [far.symm] at k
    change 2*t*far _ _ ≤ _
    have k2 := mul_le_mul_of_nonneg_left k (show 0 ≤ 2*t by positivity)
    have k3 : 0 ≤ δ*t*w.length := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hn k3]
  · change far _ _ ≤ _
    rw [far.symm]; refine (hcell x c d).trans ?_
    have : 0 ≤ 540*n.val*δ*(t*group.colorScale) := by positivity
    nlinarith
  · have k1 := hcell x c d
    have k2 : group.chord (travel (shift a b δ U) x (oriented c d)) ≤ group.chord (travel U x (oriented c d))+
        far (travel (shift a b δ U) x (oriented c d)) (travel U x (oriented c d))/group.colorScale := by
      unfold Gauge.chord; change _/group.colorScale ≤ _/group.colorScale+_
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hc.le
      have := norm_add_le (fund (travel U x (oriented c d))-1) (fund (travel (shift a b δ U) x (oriented c d))-fund (travel U x (oriented c d)))
      rwa [show fund (travel U x (oriented c d))-1+(fund (travel (shift a b δ U) x (oriented c d))-fund (travel U x (oriented c d)))=
        fund (travel (shift a b δ U) x (oriented c d))-1 by abel] at this
    have k3 : far (travel (shift a b δ U) x (oriented c d)) (travel U x (oriented c d))/group.colorScale ≤ t/2 := by
      rw [div_le_iff₀ hc]
      have := mul_le_mul_of_nonneg_right hs (show 0 ≤ group.colorScale*(t/2) by positivity)
      linarith
    linarith [hleft x c d]

lemma ring_flags {U : Config group n} {t δ : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (h : flags (t/2) U=∅) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) (hs : 540*n.val*δ ≤ 1) (a b : Axis) : flags t (shift a b δ U)=∅ := by
  ext x; rw [flags_spec]; simp only [Finset.notMem_empty,iff_false]
  rintro ⟨p,-,hp⟩
  exact not_lt.mpr ((shift_near ht ht1 h h0 h1 hs a b).face_right p) hp

lemma good_measurable (a b : Axis) (δ : ℝ) : MeasurableSet {U : Config group n | Good a b δ U} := by
  have h (c : Axis) : Measurable fun U : Config group n => |half (ring c U 0)| :=
    (continuous_abs.comp (half_cont.comp (ring_cont c 0))).measurable
  exact (measurableSet_le measurable_const (h a)).union (measurableSet_le measurable_const (h b))

/-- The distance to the harmful background that a good field has to keep. -/
def gap (N : Side) : ℝ := ((N.val:ℝ)^12)⁻¹
lemma gap_pos (N : Side) : 0 < gap N := by have : (0:ℝ)<N.val := by exact_mod_cast N.property
                                           unfold gap; positivity
lemma gap_le (N : Side) : gap N ≤ 1 := by
  have h : (1:ℝ) ≤ N.val := by exact_mod_cast N.property
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h)

/-- The weight of the fields with small plaquettes. -/
def mass (S : Config group n → ℝ) (t : ℝ) (U : Config group n) : ℝ := {U | flags t U=∅}.indicator (fun U => Real.exp (-S U)) U
lemma mass_nonneg (S : Config group n → ℝ) (t : ℝ) (U : Config group n) : 0 ≤ mass S t U :=
  Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

lemma mass_on {S : Config group n → ℝ} {t : ℝ} {U : Config group n} (h : flags t U=∅) : mass S t U=Real.exp (-S U) :=
  Set.indicator_of_mem (s:={U | flags t U=∅}) h _
lemma mass_off {S : Config group n → ℝ} {t : ℝ} {U : Config group n} (h : ¬flags t U=∅) : mass S t U=0 :=
  Set.indicator_of_notMem (s:={U | flags t U=∅}) h _

/-- The good fields carry at least a quarter of the weight. -/
theorem share {S : Config group n → ℝ} {t δ : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (h0 : 0 ≤ δ) (h1 : δ ≤ 1/8)
    (hs : 540*n.val*δ ≤ 1) (hc : (n.val:ℝ)^2*(group.colorScale*(t/2)) ≤ 1/2) {a b : Axis} (hab : a≠b)
    (hi : Integrable (mass S t) (prior group n)) (hi2 : Integrable (mass S (t/2)) (prior group n))
    (hS : ∀ U, flags (t/2) U=∅ → |S U-S (shift a b δ U)| ≤ 1) :
    ∫ U,mass S (t/2) U ∂prior group n ≤ 4*∫ U in {U | Good a b δ U},mass S t U ∂prior group n := by
  set g : Config group n → ℝ := {U | Good a b δ U}.indicator (mass S t) with hg
  have g0 (U) : 0 ≤ g U := Set.indicator_nonneg (fun _ _ => mass_nonneg _ _ _) _
  have gi : Integrable g (prior group n) := hi.indicator (good_measurable a b δ)
  have hT := shift_preserves (n:=n) hab δ
  have gT : Integrable (g ∘ shift a b δ) (prior group n) := hT.integrable_comp_of_integrable gi
  have eT : ∫ U,g (shift a b δ U) ∂prior group n=∫ U,g U ∂prior group n := by
    have := integral_map (μ:=prior group n) hT.measurable.aemeasurable (hT.map_eq.symm ▸ gi.aestronglyMeasurable)
    rw [hT.map_eq] at this; exact this.symm
  have hp (U) : mass S (t/2) U ≤ g U+3*g (shift a b δ U) := by
    by_cases hU : flags (t/2) U=∅
    · have hU2 : flags t U=∅ := by
        ext x; rw [flags_spec]; simp only [Finset.notMem_empty,iff_false]
        rintro ⟨p,-,hp⟩
        exact not_lt.mpr ((shift_near ht ht1 hU h0 (h1.trans (by norm_num)) hs a b).face_left p) hp
      have e1 : mass S (t/2) U=Real.exp (-S U) := mass_on hU
      by_cases hG : Good a b δ U
      · have e2 : g U=Real.exp (-S U) := (Set.indicator_of_mem (s:={U | Good a b δ U}) hG _).trans (mass_on hU2)
        rw [e1,e2]; linarith [g0 (shift a b δ U)]
      · have k := shift_good (flat_of (half_pos_nonneg ht) hU) a b h1 hc hG
        have k2 := ring_flags ht ht1 hU h0 (h1.trans (by norm_num)) hs a b
        have e2 : g (shift a b δ U)=Real.exp (-S (shift a b δ U)) := (Set.indicator_of_mem (s:={U | Good a b δ U}) k _).trans (mass_on k2)
        rw [e1,e2]
        have k3 := (abs_le.mp (hS U hU)).1
        have k4 : Real.exp (-S U) ≤ Real.exp 1*Real.exp (-S (shift a b δ U)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have k5 := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos (-S (shift a b δ U))).le
        linarith [g0 U]
    · have e1 : mass S (t/2) U=0 := mass_off hU
      rw [e1]; linarith [g0 U,g0 (shift a b δ U)]
  refine (integral_mono hi2 (gi.add (gT.const_mul 3)) hp).trans_eq ?_
  rw [← integral_indicator (good_measurable a b δ)]
  refine (integral_add gi (gT.const_mul 3)).trans ?_
  rw [integral_const_mul]; change _+3*∫ U,g (shift a b δ U) ∂_=_
  rw [eT]; ring

end YM.CF.Toron
end
