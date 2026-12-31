import TargetReconstruction.Cone.PowerBoundPlate
import TargetReconstruction.Cone.PowerBoundForm

namespace TargetReconstruction.Cone
open Complex MeasureTheory Filter Paper Heat
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
namespace Power

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {k : ℕ} {u : Fin k → V} {η : Fin k → ℝ → ℝ} {g : Fin k → (Fin 3 → ℝ) → ℝ}
  {c z d t : ℝ}

def Under (η : Fin k → ℝ → ℝ) (c : ℝ) := ∀ i, ∀ s ∈ tsupport (η i), s < c

lemma clearance (h : Layers η g) (hu : Under η z) (hz : z < c) :
    ∃ d, 0 < d ∧ d ≤ 1 ∧ z + d ≤ c ∧ Under η (z-d) := by
  let K := ⋃ i, tsupport (η i)
  have hc : IsCompact K := isCompact_iUnion fun i => (h.1 i).1.1.2.isCompact
  obtain ⟨m,hm,hb⟩ : ∃ m < z, ∀ s ∈ K, s ≤ m := by
    by_cases ne : K.Nonempty
    · obtain ⟨m,hM,hm⟩ := hc.exists_isMaxOn ne continuousOn_id
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hM
      exact ⟨m,hu i m hi,fun s hs => hm hs⟩
    · exact ⟨z-1,by linarith,fun s hs => (ne ⟨s,hs⟩).elim⟩
  let d := min 1 (min (c-z) ((z-m)/2))
  exact ⟨d,lt_min one_pos (lt_min (sub_pos.mpr hz) (half_pos (sub_pos.mpr hm))),min_le_left _ _,
    by linarith [show d ≤ c-z from (min_le_right _ _).trans (min_le_left _ _)],
    fun i s hs => by linarith [hb s (Set.mem_iUnion.mpr ⟨i,hs⟩),
      show d ≤ (z-m)/2 from (min_le_right _ _).trans (min_le_right _ _)]⟩

def cut (c t : ℝ) (w : FWord V) := fmove (back (c*t)) w

omit [AddCommGroup V] [Module ℂ V] in
lemma before (h : Layers η g) (hu : Under η c) (u : Fin k → V) (ht : 0 < t) :
    Before (cut c t (scaled u η g t)) := by
  have bump (i) := plate_smooth (h.1 i).1 (h.1 i).2 ht
  have ord : Ordered (scaled u η g t) := by
    constructor
    · intro e he
      obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp he
      exact ⟨(bump i).1,(bump i).2.1⟩
    · exact List.pairwise_ofFn.mpr fun i j hij x hx y hy => (div_lt_div_iff_of_pos_right ht).mp
        (h.2 i j hij _ ((bump i).2.2 x hx).1 _ ((bump j).2.2 y hy).1)
  refine ⟨move_order ord _,fun e he x hx => ?_⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hp
  have a := (div_lt_iff₀ ht).mp (hu i _ ((bump i).2.2 _ (move_mem hx)).1)
  rw [PiLp.sub_apply,back_time] at a
  linarith

omit [AddCommGroup V] [Module ℂ V] in
lemma inserted {f : ℝ → ℝ} {b : (Fin 3 → ℝ) → ℝ} (hf : TimeBump f) (hb : Bump b)
    (hc : ∀ s ∈ tsupport f, s < c) (hz : ∀ s ∈ tsupport f, Under η s)
    (h : Layers η g) (hu : Under η c) (u : Fin k → V) (v : V) (ht : 0 < t) :
    Before (cut c t ((v,plate f t b) :: scaled u η g t)) := by
  obtain ⟨hs,hk,hm⟩ := plate_smooth hf hb ht
  obtain ⟨⟨ho,hp⟩,ha⟩ := before h hu u ht
  have he : TestBump (centered f b c t) := centered_bump hf hb c ht
  change Before ((v,centered f b c t) :: cut c t (scaled u η g t))
  refine ⟨⟨List.forall_mem_cons.mpr ⟨he,ho⟩,List.pairwise_cons.mpr ⟨?_,hp⟩⟩,
    List.forall_mem_cons.mpr ⟨?_,ha⟩⟩
  · intro e he' x hx y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he'
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hp
    have a := hz _ (hm _ (move_mem hx)).1 i _
      ((plate_smooth (h.1 i).1 (h.1 i).2 ht).2.2 _ (move_mem hy)).1
    simpa using (div_lt_div_iff_of_pos_right ht).mp a
  · intro x hx
    have a := (div_lt_iff₀ ht).mp (hc _ (hm _ (move_mem hx)).1)
    rw [PiLp.sub_apply,back_time] at a
    linarith

def Dominated (o : Ops V) (G : Points V) (U : ℝ → FWord V) :=
  ∃ B : ℝ → ℝ, Growth B ∧ ∀ t, 0 < t → t ≤ 1 → ∀ w : S V,
    ‖fcorr G (fmirror o w.val ++ U t)‖ ≤ B t * size o G w.val

lemma Dominated.growth {U : ℝ → FWord V} (h : Dominated o G U) (hu : ∀ t, 0 < t → Before (U t)) :
    Growth fun t => size o G (U t) := by
  obtain ⟨B,hB,e⟩ := h
  obtain ⟨n,C,hC,H⟩ := hB
  refine ⟨n,C,hC,fun t ht h1 => ?_⟩
  let w : S V := ⟨U t,hu t ht⟩
  have hle := (re_le_norm _).trans (e t ht h1 w)
  by_cases hp : 0 < size o G (U t)
  · refine le_trans ?_ (H t ht h1)
    apply le_of_mul_le_mul_right _ hp
    rw [← pow_two]
    exact (Real.sq_sqrt (Real.sqrt_pos.mp hp).le).le.trans hle
  · exact le_trans (le_of_not_gt hp) (by positivity)

lemma translate_insert (o : Ops V) (v : V) (c z d t : ℝ) (w U : FWord V)
    (f : ℝ → ℝ) (b : (Fin 3 → ℝ) → ℝ) :
    fmove (((c-z)*t) • axis 3) (fmirror o w ++ cut c t ((v,plate f t b) :: U)) =
    fmirror o (fmove (back (d*t)) (cut (c-z-d) t w)) ++
      (v,centered f b z t) :: fmove (back (d*t)) (cut (z-d) t U) := by
  have app (a : Space) (w u : FWord V) : fmove a (w ++ u) = fmove a w ++ fmove a u :=
    List.map_append
  unfold cut
  rw [app,move_move,move_move,move_move,
    show back (d*t) + back ((c-z-d)*t) = back ((c-z)*t) by unfold back; module,
    show back (d*t) + back ((z-d)*t) = back (z*t) by unfold back; module,
    show ((c-z)*t) • axis 3 + back (c*t) = back (z*t) by unfold back; module,mirror_move]
  rfl

lemma near {f : ℝ → ℝ} {b : (Fin 3 → ℝ) → ℝ} (h : RightAngles o G) (v : V)
    (hf : TimeBump f) (hb : Bump b) (hd : 0 < d) (hd1 : d ≤ 1) (hz : z+d ≤ c)
    (hs : tsupport f ⊆ Metric.closedBall z (d/2))
    (U : ℝ → FWord V) (hu : ∀ t, 0 < t → Before (cut (z-d) t (U t)))
    (hg : Growth fun t => size o G (cut (z-d) t (U t)))
    (hw : ∀ t, 0 < t → Before (cut c t ((v,plate f t b) :: U t))) :
    Dominated o G fun t => cut c t ((v,plate f t b) :: U t) := by
  obtain ⟨N,C,s,hC,H⟩ := energy h v
  let A := fun t => C / (d*t)^N
  let B := fun t => s.sup (schwartzSeminormFamily ℂ Space ℂ) (test (centered f b z t))
  let D := fun t => size o G (cut (z-d) t (U t))
  have hB (t) : 0 ≤ B t := apply_nonneg _ _
  have hD (t) : 0 ≤ D t := Real.sqrt_nonneg _
  refine ⟨fun t => A t * B t * D t, ?_, fun t ht h1 w => ?_⟩
  · obtain ⟨n,P,hP,p⟩ := seminorms hf hb z s
    obtain ⟨m,Q,hQ,q⟩ := hg
    refine ⟨N+n+m,C/d^N*P*Q,by positivity,fun t ht h1 => ?_⟩
    have a : 0 ≤ A t := by unfold A; positivity
    rw [pow_add,pow_add,← div_mul_div_comm,← div_mul_div_comm]
    apply mul_le_mul _ (q t ht h1) (hD _) (by positivity)
    exact mul_le_mul (by unfold A; rw [mul_pow,div_div]) (p t ht h1) (hB _) (by positivity)
  · have hp := mul_pos hd ht
    have hn : 0 ≤ (c-z-d)*t := mul_nonneg (by linarith) ht.le
    have ht' (x) (hx : x ∈ tsupport (centered f b z t)) : |x 3| ≤ d*t/2 := by
      have a := hs ((plate_smooth hf hb ht).2.2 _ (move_mem hx)).1
      rw [Metric.mem_closedBall,Real.dist_eq,PiLp.sub_apply,back_time] at a
      rw [show (x 3 - -(z*t))/t-z = x 3/t by field_simp; ring,
        abs_div,abs_of_pos ht,div_le_iff₀ ht] at a
      linarith
    have ord := both o w.property (hw t ht)
    have ord' := move_order ord (((c-z)*t) • axis 3)
    rw [translate_insert] at ord'
    rw [← translate h ord (((c-z)*t) • axis 3), translate_insert]
    refine (H _ hp (mul_le_one₀ hd1 ht.le h1) _ (centered_bump hf hb z ht) ht' _ _
      (move_before w.property hn) (hu t ht) ord').trans ?_
    change A t * B t * size o G _ * D t ≤ _
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (contract h w.property hn)
      (mul_nonneg (mul_nonneg (by unfold A; positivity) (hB t)) (hD t))

lemma combine (h : RightAngles o G) (v : V) (U : ℝ → FWord V) (b : (Fin 3 → ℝ) → ℝ)
    (f g : ℝ → ℝ) (hf : ∀ t, 0 < t → Before (cut c t ((v,plate f t b) :: U t)))
    (hg : ∀ t, 0 < t → Before (cut c t ((v,plate g t b) :: U t)))
    (pf : Dominated o G fun t => cut c t ((v,plate f t b) :: U t))
    (pg : Dominated o G fun t => cut c t ((v,plate g t b) :: U t)) :
    Dominated o G fun t => cut c t ((v,plate (f+g) t b) :: U t) := by
  obtain ⟨A,hA,a⟩ := pf
  obtain ⟨B,hB,b'⟩ := pg
  refine ⟨_,hA.add hB,fun t ht h1 w => ?_⟩
  have e : centered (f+g) b c t = centered f b c t + centered g b c t := by
    funext x; simp [centered,plate,mul_add,add_mul]
  change ‖fcorr G (fmirror o w.val ++ (v,centered (f+g) b c t) :: cut c t (U t))‖ ≤ _
  rw [e,add_slot h (fmirror o w.val) (cut c t (U t)) v (centered f b c t) (centered g b c t)
    (both o w.property (hf t ht)) (both o w.property (hg t ht)),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (a t ht h1 w) (b' t ht h1 w))

/-- Induct from the latest field, moving the time origin to each piece of its profile. -/
lemma word (h : RightAngles o G) (u : Fin k → V) (hL : Layers η g) (hc : Under η c) :
    Growth fun t => size o G (cut c t (scaled u η g t)) := by
  induction k generalizing c with
  | zero =>
    exact ⟨0,size o G [],Real.sqrt_nonneg _,by simp [scaled,cut,fmove]⟩
  | succ k ih =>
    let v := u 0
    let b := g 0
    let u' (i : Fin k) := u i.succ
    let η' (i : Fin k) := η i.succ
    let g' (i : Fin k) := g i.succ
    let U := scaled u' η' g'
    have hl : Layers η' g' := ⟨fun i => hL.1 i.succ,
      fun i j hij => hL.2 _ _ (Fin.succ_lt_succ_iff.mpr hij)⟩
    have hu : Under η' c := fun i => hc i.succ
    have hz : ∀ s ∈ tsupport (η 0), Under η' s :=
      fun s hs i => hL.2 0 i.succ (Fin.succ_pos _) s hs
    have ins (f : ℝ → ℝ) (hf : TimeBump f) (hs : tsupport f ⊆ tsupport (η 0)) (t) (ht : 0 < t) :
        Before (cut c t ((v,plate f t b) :: U t)) :=
      inserted hf (hL.1 0).2 (fun s h => hc 0 _ (hs h)) (fun s h => hz _ (hs h)) hl hu u' v ht
    have e (t) : scaled u η g t = (v,plate (η 0) t b) :: U t := List.ofFn_succ
    simp only [e]
    apply Dominated.growth _ (ins _ (hL.1 0).1 (fun _ e => e))
    apply localize (hL.1 0).1 (fun f => Dominated o G fun t => cut c t ((v,plate f t b) :: U t))
    · refine ⟨fun _ => 0,⟨0,0,le_rfl,by simp⟩,fun t ht h1 w => ?_⟩
      change ‖fcorr G (fmirror o w.val ++ (v,centered 0 b c t) :: cut c t (U t))‖ ≤ _
      rw [show centered 0 b c t = 0 by funext x; simp [centered,plate],zero_slot,norm_zero,zero_mul]
    · exact fun f g hf hg sf sg => combine h v U b f g (ins _ hf sf) (ins _ hg sg)
    · intro z hZ
      obtain ⟨d,hd,hd1,hc',hu'⟩ := clearance hl (hz z hZ) (hc 0 _ hZ)
      refine ⟨d/2,half_pos hd,fun f hf hs hr => ?_⟩
      exact near h v hf (hL.1 0).2 hd hd1 hc' hr U (fun _ ht => before hl hu' u' ht)
        (ih u' hl hu') (ins _ hf hs)

end Power

open Power in
/-- Bound the reflected pair by the squared norm at the smallest time separation. -/
theorem powerNode : PowerNode := by
  intro V _ _ o G h k u η g hl
  have hc : Under η (1/2) := fun i s hs => by linarith [(abs_lt.mp ((hl.1 i).1.2 s hs)).2]
  obtain ⟨N,C,hC,H⟩ := word h u hl hc
  refine ⟨N+N,C*C,fun t ht h1 T hT a ha => ?_⟩
  let U := scaled u η g t
  let w := cut (1/2) t U
  have hw : Before w := before hl hc u ht
  let s := (T-t)/2
  have hs : 0 ≤ s := by unfold s; linarith
  have e : fmove (back s) w = fmove (back (T/2)) U := by
    unfold w cut
    rw [move_move,show back s + back (1/2*t) = back (T/2) by unfold s back; module]
  have b := space h (move_before hw hs) ha
  rw [e,mirror_move,move_move,show a + back (T/2) = a - (T/2) • axis 3 by rfl] at b
  refine b.trans ?_
  rw [← e,pow_add,← div_mul_div_comm,← pow_two]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((contract h hw hs).trans (H t ht h1)) _

end
end TargetReconstruction.Cone
