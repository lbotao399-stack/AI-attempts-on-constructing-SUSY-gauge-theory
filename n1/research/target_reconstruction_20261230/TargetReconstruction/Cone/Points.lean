import TargetReconstruction.Cone.PointsBump
import TargetReconstruction.Cone.Steps

namespace TargetReconstruction.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff ComplexConjugate
noncomputable section

namespace PointLimit
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V} {k : ℕ}

def gap (r : ℝ) (w : PWord V) : Prop :=
  (∀ e ∈ w, e.2 3 < -r) ∧ w.Pairwise fun e f => f.2 3 + 2*r < e.2 3

def back (t : ℝ) (w : PWord V) := shift (-(t • axis 3)) w

omit [AddCommGroup V] [Module ℂ V] in
@[simp] theorem back_zero (w : PWord V) : back 0 w = w := by simp [back,shift]

omit [AddCommGroup V] [Module ℂ V] in
theorem back_ready {w : PWord V} (hw : Ready w) {t : ℝ} (ht : 0 ≤ t) : Ready (back t w) := by
  unfold back shift
  refine ⟨?_,?_, List.pairwise_map.mpr (hw.2.2.imp ?_)⟩
  · have e : places (w.map fun e => (e.1, e.2 + -(t • axis 3))) =
        (places w).map (fun x => x + -(t • axis 3)) := by simp [places,Function.comp_def]
    rw [Apart, e]
    exact hw.1.map fun _ _ he => add_right_cancel he
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    simp [axis]
    linarith [hw.2.1 _ ha]
  · intro a b hab
    simpa using hab

/-- Separate tied times by more than two support radii. -/
def paths (w : PWord V) : Paths V :=
  List.ofFn fun i : Fin w.length => ((w.get i).1,
    (⟨fun r : ℝ => (w.get i).2 - ((3*(i.val : ℝ)+2)*r) • axis 3, by fun_prop⟩ : C(ℝ, Space)))

omit [AddCommGroup V] [Module ℂ V] in
@[simp] theorem start (w : PWord V) : eval (paths w) 0 = w := by
  simp [eval,paths,List.map_ofFn,Function.comp_def]

omit [AddCommGroup V] [Module ℂ V] in
theorem separated {r : ℝ} (hr : 0 < r) {w : PWord V} (hw : Ready w) :
    gap r (eval (paths w) r) := by
  rw [eval,paths,List.map_ofFn]
  constructor
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    simp [axis]
    have hi := hw.2.1 _ (List.get_mem w i)
    simp only [List.get_eq_getElem] at hi
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hr.le]
  · apply List.pairwise_ofFn.mpr
    intro i j hij
    have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have e := List.pairwise_iff_get.mp hw.2.2 i j hij
    simp [axis] at e ⊢
    nlinarith

omit [AddCommGroup V] [Module ℂ V] in
theorem gap_back {r t : ℝ} {w : PWord V} (hw : gap r w) (ht : 0 ≤ t) : gap r (back t w) := by
  refine ⟨?_, List.pairwise_map.mpr (hw.2.imp ?_)⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    simp [axis]
    linarith [hw.1 _ ha]
  · intro a b hab
    simp [axis]
    linarith

omit [AddCommGroup V] [Module ℂ V] in
theorem decreasing {r : ℝ} (hr : 0 < r) {w : PWord V}
    (hw : w.Pairwise fun e f => f.2 3 + 2*r < e.2 3) : Decreasing (smear r w) := by
  refine ⟨?_, List.pairwise_map.mpr (hw.imp ?_)⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a.2 r)
      fun x hx => rho_dist hr fun he => hx (show (rho r a.2 x : ℂ) = 0 by simp [he])
  · intro a b hab x hx y hy
    have h1 := abs_le.mp (test_dist hr (a := a.2) hx)
    have h2 := abs_le.mp (test_dist hr (a := b.2) hy)
    linarith

omit [AddCommGroup V] [Module ℂ V] in
theorem past {r : ℝ} (hr : 0 < r) {w : PWord V} (hw : gap r w) : TargetReconstruction.Past (smear r w) := by
  refine ⟨decreasing hr hw.2, ?_⟩
  intro e he x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  linarith [(abs_le.mp (test_dist hr (a := a.2) hx)).2,hw.1 a ha]

theorem pair_dec {r : ℝ} (hr : 0 < r) {a b : PWord V} (ha : gap r a) (hb : gap r b) :
    Decreasing (smear r (refl o a ++ b)) := by
  apply decreasing hr
  refine List.pairwise_append.mpr ⟨List.pairwise_reverse.mpr (List.pairwise_map.mpr (ha.2.imp ?_)), hb.2, ?_⟩
  · intro a b hab
    simp only [flip_time]
    linarith
  · intro e he f hf
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
    simp only [flip_time]
    linarith [ha.1 _ hd, hb.1 _ hf]

theorem translate (h : RightAngles o G) (r : ℝ) (w : PWord V)
    (hd : Decreasing (smear r w)) (z : Space) :
    value G (smear r (shift z w)) = value G (smear r w) := by
  obtain ⟨n,a,rfl⟩ : ∃ n, ∃ a : Fin n → V × Space, w = List.ofFn a := ⟨_,_,(List.ofFn_get _).symm⟩
  simp only [smear, shift, List.map_ofFn, Function.comp_def, value_fn] at hd ⊢
  rw [← integral_add_right_eq_self _ (fun _ : Fin n => z)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have he (i : Fin n) : test r ((a i).2 + z) (x i + z) = test r (a i).2 (x i) := by
    change (rho r _ _ : ℂ) = (rho r _ _ : ℂ)
    simp [rho]
  simp only [Pi.add_apply, he]
  by_cases hz : (∏ i, test r (a i).2 (x i)) = 0
  · simp [hz]
  have hm (i) : x i ∈ tsupport (test r (a i).2) :=
    subset_tsupport _ (fun e => hz (Finset.prod_eq_zero (Finset.mem_univ i) e))
  have hi : StrictAnti fun i => x i 3 := fun i j hij =>
    List.pairwise_ofFn.mp hd.2 hij _ (hm i) _ (hm j)
  exact congrArg (_ * ·) (h.translation _ z x _ fun i j e => hi.injective (congrArg (fun u : Space => u 3) e))

omit [AddCommGroup V] [Module ℂ V] in
theorem earlier (r t : ℝ) (w : PWord V) : Earlier t (smear r w) (smear r (back t w)) := by
  simp only [Earlier, smear, back, shift,List.map_map,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  refine List.forall₂_iff_get.mpr ⟨rfl, fun i hi _ => ⟨rfl, fun x => ?_⟩⟩
  generalize w.get ⟨i,hi⟩ = e
  change (rho r (e.2 + -(t • axis 3)) (x - t • axis 3) : ℂ) = (rho r e.2 x : ℂ)
  simp [rho,← sub_eq_add_neg]

theorem shift_pair (o : Ops V) (a b : PWord V) (s t : ℝ) :
    refl o (back s a) ++ back t b = shift (s • axis 3) (refl o a ++ back (s+t) b) := by
  have hf (x : Space) : flip (x + -(s • axis 3)) = flip x + s • axis 3 := by
    ext i
    fin_cases i <;> simp [flip, axis]
    ring
  simp only [refl,back,shift,List.map_append,List.map_reverse,List.map_map,Function.comp_def,hf]
  congr 1
  apply List.map_congr_left
  intro e _
  simp [add_smul]
  abel

def K (o : Ops V) (G : Points V) (r : ℝ) (a b : PWord V) :=
  value G (smear r (refl o a ++ b))

theorem sym_shift (h : RightAngles o G) {r : ℝ} (hr : 0 < r) {a b : PWord V}
    (ha : gap r a) (hb : gap r b) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    K o G r (back s a) (back t b) = K o G r a (back (s+t) b) := by
  unfold K
  rw [shift_pair]
  exact translate h r _ (pair_dec hr ha (gap_back hb (add_nonneg hs ht))) _

theorem pos (h : RightAngles o G) {r : ℝ} (hr : 0 < r) {n : ℕ} (c : Fin n → ℂ) (w : Fin n → PWord V)
    (hw : ∀ i, gap r (w i)) : 0 ≤ (∑ i, ∑ j, conj (c i) * c j * K o G r (w i) (w j)).re := by
  simpa only [K,smear,List.map_append,form] using h.positive n c (fun i => smear r (w i))
    (fun i => smear r (refl o (w i))) (fun i => past hr (hw i)) (fun i => reflected _ _ _)

/-- The difference of two translates has nonnegative square, so a positive increment would double without bound. -/
theorem contract (h : RightAngles o G) {r : ℝ} (hr : 0 < r) {a : PWord V} (ha : gap r a)
    {t : ℝ} (ht : 0 ≤ t) : (K o G r a (back t a)).re ≤ (K o G r a a).re := by
  let f := fun s => (K o G r a (back s a)).re
  have step (s : ℝ) (hs : 0 ≤ s) : 2 * (f s - f 0) ≤ f (s+s) - f 0 := by
    have p := pos h hr ![1,-1] ![a,back s a] (by intro i; fin_cases i; exact ha; exact gap_back ha hs)
    have e : K o G r (back s a) a = K o G r a (back s a) := by
      simpa using sym_shift h hr ha ha hs (le_refl (0:ℝ))
    simp [Fin.sum_univ_two, e, sym_shift h hr ha ha hs hs] at p
    simp only [f,back_zero]
    linarith
  obtain ⟨C,hC⟩ := h.bounded _ _ (fun s => smear r (back s a)) (past hr ha)
    (reflected o r a) (fun s _ => earlier r s a)
  have upper (s) (hs : 0 ≤ s) : f s ≤ C := by
    apply le_trans (re_le_norm _)
    simpa only [K,smear,List.map_append] using hC s hs
  change f t ≤ _
  rw [show (K o G r a a).re = f 0 by simp [f]]
  by_contra! gt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((C-f 0)/(f t-f 0)) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ (sub_pos.mpr gt)] at hn
  have lower (m : ℕ) : ∃ s ≥ (0:ℝ), 2^m * (f t-f 0) ≤ f s - f 0 := by
    induction m with
    | zero => exact ⟨t,ht,by simp⟩
    | succ m ih =>
      obtain ⟨s,hs,e⟩ := ih
      refine ⟨s+s,add_nonneg hs hs,?_⟩
      rw [pow_succ]
      linarith [step s hs]
  obtain ⟨s,hs,e⟩ := lower n
  linarith [upper s hs]

def reflectPath (o : Ops V) (w : Paths V) : Paths V :=
  (w.map fun e => (o.star e.1, (⟨fun r => flip (e.2 r), by unfold flip; fun_prop⟩ : C(ℝ, Space)))).reverse

def backPath (t : ℝ) (w : Paths V) : Paths V :=
  w.map fun e => (e.1, (⟨fun r => e.2 r + -(t • axis 3), by fun_prop⟩ : C(ℝ, Space)))

@[simp] theorem eval_reflect (o : Ops V) (w : Paths V) (r : ℝ) :
    eval (reflectPath o w) r = refl o (eval w r) := by
  simp [eval,reflectPath,refl,List.map_reverse,Function.comp_def]

omit [AddCommGroup V] [Module ℂ V] in
@[simp] theorem eval_back (t : ℝ) (w : Paths V) (r : ℝ) :
    eval (backPath t w) r = back t (eval w r) := by
  simp [eval,backPath,back,shift,Function.comp_def]

omit [AddCommGroup V] [Module ℂ V] in
@[simp] theorem eval_append (a b : Paths V) (r : ℝ) : eval (a ++ b) r = eval a r ++ eval b r := by
  simp [eval]

variable {a b : PWord V}

theorem lim_back (h : RightAngles o G) (ha : Ready a) (hb : Ready b) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun r => K o G r (eval (paths a) r) (back t (eval (paths b) r))) (𝓝[>] 0)
      (𝓝 (corr G (refl o a ++ back t b))) := by
  simpa only [eval_append,eval_reflect,eval_back,start,K] using
    limit h (reflectPath o (paths a) ++ backPath t (paths b))
      (by simpa only [eval_append,eval_reflect,eval_back,start] using ready_append (o := o) ha (back_ready hb ht))

theorem lim (h : RightAngles o G) (ha : Ready a) (hb : Ready b) :
    Tendsto (fun r => K o G r (eval (paths a) r) (eval (paths b) r)) (𝓝[>] 0)
      (𝓝 (corr G (refl o a ++ b))) := by simpa using lim_back h ha hb (le_refl 0)

theorem positive (h : RightAngles o G) (n : ℕ) (c : Fin n → ℂ) (w : Fin n → PWord V) (hw : ∀ i, Ready (w i)) :
    0 ≤ (∑ i, ∑ j, conj (c i) * c j * corr G (refl o (w i) ++ w j)).re := by
  have hl := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    (lim h (hw i) (hw j)).const_mul (conj (c i) * c j)
  refine ge_of_tendsto (continuous_re.continuousAt.tendsto.comp hl) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact pos h hr c (fun i => eval (paths (w i)) r) fun i => separated hr (hw i)

theorem null_congr (G : Points V) {x : Fin k → Space} (hx : Function.Injective x)
    {v u : Fin k → V} (e : ∀ i, IsNull G (v i - u i)) : G k x v = G k x u := by
  classical
  have aux (s : Finset (Fin k)) : G k x (fun i => if i ∈ s then v i else u i) = G k x u := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let z := fun j => if j ∈ s then v j else u j
      have h := e i k i z x hx
      rw [MultilinearMap.map_update_sub, sub_eq_zero] at h
      have ev : Function.update z i (v i) = fun j => if j ∈ insert i s then v j else u j := by
        funext j
        by_cases hj : j = i <;> simp [hj,z]
      have eu : Function.update z i (u i) = z := by
        funext j
        by_cases hj : j = i <;> simp [hj,z,hi]
      rw [ev,eu] at h
      exact h.trans ih
  simpa using aux Finset.univ

theorem double (h : RightAngles o G) (u v : PWord V) (hu : Apart (u ++ v)) :
    corr G (u ++ refl o (refl o v)) = corr G (u ++ v) := by
  obtain ⟨m,p,rfl⟩ : ∃ m, ∃ p : Fin m → V × Space, u = List.ofFn p := ⟨_,_,(List.ofFn_get _).symm⟩
  obtain ⟨n,q,rfl⟩ : ∃ n, ∃ q : Fin n → V × Space, v = List.ofFn q := ⟨_,_,(List.ofFn_get _).symm⟩
  simp only [refl,List.map_reverse,List.reverse_reverse,Function.comp_def,twice,
    List.map_ofFn,← List.ofFn_fin_append,corr_fn]
  simp only [Apart,places,← List.ofFn_fin_append,List.map_ofFn,List.nodup_ofFn] at hu
  let z := fun i => (o.star (o.star (q i).1), (q i).2)
  have eq : (fun i => (Fin.append p z i).2) = fun i => (Fin.append p q i).2 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [z]
  change G _ (fun i => (Fin.append p z i).2) (fun i => (Fin.append p z i).1) = _
  rw [eq]
  apply null_congr G hu
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left,sub_self]
    intro k i w x _
    exact MultilinearMap.map_coord_zero _ i (by simp)
  · simp only [Fin.append_right,z]
    exact h.star_star _

theorem symmetry (h : RightAngles o G) (ha : Ready a) (hb : Ready b) :
    corr G (refl o a ++ b) = conj (corr G (refl o b ++ a)) := by
  let w := reflectPath o (paths b) ++ paths a
  have hw : Apart (eval w 0) := by simpa [w] using ready_append (o := o) hb ha
  have hr := limit h (reflectPath o w) (by rw [eval_reflect]; exact apart_refl hw)
  have eq : corr G (eval (reflectPath o w) 0) = corr G (refl o a ++ b) := by
    rw [eval_reflect,show eval w 0 = refl o b ++ a by simp [w]]
    have app (u v : PWord V) : refl o (u ++ v) = refl o v ++ refl o u := by simp [refl]
    rw [app]
    exact double h _ _ (ready_append ha hb)
  rw [eq] at hr
  apply tendsto_nhds_unique hr
  have hl := continuous_star.continuousAt.tendsto.comp (limit h w hw)
  rw [show eval w 0 = refl o b ++ a by simp [w]] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [eval_reflect]
  exact (h.real _ _ (by
    simp only [w,eval_append,eval_reflect]
    exact pair_dec hr (separated hr hb) (separated hr ha)) (reflected _ _ _)).symm

theorem diag (h : RightAngles o G) (ha : Ready a) {t : ℝ} (ht : 0 ≤ t) :
    (corr G (refl o (back t a) ++ back t a)).re ≤ (corr G (refl o a ++ a)).re := by
  let w := backPath t (paths a)
  have hw : Ready (eval w 0) := by simpa [w] using back_ready ha ht
  have hl := limit h (reflectPath o w ++ w) (by
    rw [eval_append,eval_reflect]; exact ready_append hw hw)
  simp only [eval_append,eval_reflect,w,eval_back,start] at hl
  refine le_of_tendsto_of_tendsto (continuous_re.continuousAt.tendsto.comp hl)
    (continuous_re.continuousAt.tendsto.comp (lim h ha ha)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hs := separated hr ha
  exact (congrArg Complex.re (sym_shift h hr hs hs ht ht)).le.trans (contract h hr hs (add_nonneg ht ht))

theorem bound (h : RightAngles o G) (ha : Ready a) (hb : Ready b) :
    ‖corr G (refl o a ++ b)‖ ≤ (corr G (refl o a ++ a)).re + (corr G (refl o b ++ b)).re := by
  have p (z : ℂ) := positive h 2 ![1,z] ![a,b] (by intro i; fin_cases i; exact ha; exact hb)
  have e := symmetry h hb ha
  have p₁ := p 1
  have p₂ := p (-1)
  have p₃ := p I
  have p₄ := p (-I)
  simp [Fin.sum_univ_two,e] at p₁ p₂ p₃ p₄
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  let D := (corr G (refl o a ++ a)).re + (corr G (refl o b ++ b)).re
  change _ ≤ D
  have he : D = (corr G (refl o a ++ a)).re + (corr G (refl o b ++ b)).re := rfl
  rw [show D = D/2 + D/2 by ring]
  exact add_le_add (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)

end PointLimit

/-- Reflection positivity, symmetry and bounded time translations for point words. -/
theorem pointsNode : PointsNode := by
  intro V _ _ o G h
  refine ⟨PointLimit.positive h, fun _ _ => PointLimit.symmetry h, fun a b ha hb =>
    ⟨(corr G (refl o a ++ a)).re + (corr G (refl o b ++ b)).re, fun t ht => ?_⟩⟩
  exact (PointLimit.bound h ha (PointLimit.back_ready hb ht)).trans
    (add_le_add le_rfl (PointLimit.diag h hb ht))

end
end TargetReconstruction.Cone
