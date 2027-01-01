import TargetReconstruction.LabelTurns.Nodes
import TargetReconstruction.Periodic.Point
import TargetReconstruction.Rotation.SplitSwap

/-!
# Reflection at distinct points

Shrink real radial profiles for decreasing times. Sort the times by adjacent
exchanges, splitting the two exchanged labels by parity. Continuity then
allows equal times at different points.
-/

namespace TargetReconstruction.LabelTurns
open Matrix Complex MeasureTheory Filter Paper Periodic Periodic.Point Rotation Rotation.Split
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {k : ℕ} {y : Fin k → Space}

namespace Reflection

private lemma ordered (ha : QuarterAngles o G) (v : Fin k → V)
    (hy : StrictAnti fun i => y i 3) :
    conj (G k y v) = G k (reflectedPoints y) (fun i => o.star (v i.rev)) := by
  have hd : Distinct y := hy.injective
  refine tendsto_nhds_unique_of_eventuallyEq
    (continuous_conj.continuousAt.tendsto.comp (limit ha.smooth v (inj hd)))
    (limit ha.smooth _ (inj (reflected_distinct hd))) ?_
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i < j → 2*r < y i 3 - y j 3 := by
    simp only [eventually_all]
    intro i j hij
    filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr (hy hij)))] with r hr
    linarith [hr.2]
  filter_upwards [smear_timed v hd,hs,self_mem_nhdsWithin] with r ht h hr
  refine (ha.real _ _ ⟨ht.1,List.pairwise_ofFn.mpr ?_⟩ (smear_reflected o v y hr)).symm
  intro i j hij x hx z hz
  have hr' : 0 < r := hr
  linarith [h i j hij, (abs_le.mp (test_dist hr' (a := y i) hx)).1,
    (abs_le.mp (test_dist hr' (a := y j) hz)).2]

private lemma reflectedFn (o : Ops V) (G : Points V) (f : Fin k → V × Space) :
    dots G (mirrored o (List.ofFn f)) =
      G k (reflectedPoints fun i => (f i).2) (fun i => o.star (f i.rev).1) := by
  rw [show mirrored o (List.ofFn f) =
      List.ofFn (fun i : Fin k => (o.star (f i.rev).1, mirror 3 (f i.rev).2)) by
    simp only [mirrored,List.ofFn_eq_map,← List.map_reverse,List.finRange_reverse,
      List.map_map,Function.comp_def,flip_eq_mirror]]
  exact dots_fn _ _

-- Both orders of an adjacent exchange, using just the quarter-angle laws.
private lemma direct (ha : QuarterAngles o G) (l r : Dots V) (a b : V × Space)
    (h : Sep (l ++ a :: b :: r)) (c : ℂ)
    (hc : (o.par a.1 = a.1 ∧ c = 1) ∨ (o.par a.1 = -a.1 ∧ o.par b.1 = -b.1 ∧ c = -1)) :
    dots G (l ++ b :: a :: r) = c * dots G (l ++ a :: b :: r) := by
  let m := l.length + (r.length + 2)
  let i : Fin m := ⟨l.length, by unfold m; omega⟩
  let j : Fin m := ⟨l.length + 1, by unfold m; omega⟩
  have s : (l ++ a :: b :: r).length = m := by simp [m]
  have t : (l ++ b :: a :: r).length = m := by simp [m]
  let f := ent _ s
  have e : ent _ t = f ∘ Equiv.swap i j := by
    funext k
    by_cases hi : k = i
    · subst k; simp [f, ent, i, j, List.getElem_append_right]
    by_cases hj : k = j
    · subst k; simp [f, ent, i, j, List.getElem_append_right]
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi hj]
    simp only [f,ent]
    by_cases hk : k.val < l.length
    · simp [List.getElem_append_left hk]
    have hn : k.val ≠ l.length := fun eq => hi (Fin.ext eq)
    have ho : k.val ≠ l.length + 1 := fun eq => hj (Fin.ext eq)
    simp [List.getElem_append_right (le_of_not_gt hk), List.getElem_cons,
      show k.val - l.length ≠ 0 by omega, show k.val - l.length - 1 ≠ 0 by omega]
  have u : f i = a := by simp [f, ent, i]
  have v : f j = b := by simp [f, ent, j, List.getElem_append_right]
  rw [dotEnt G _ t, dotEnt G _ s, e]
  rcases hc with ⟨ea,rfl⟩ | ⟨ea,eb,rfl⟩
  · rw [one_mul]
    exact ha.even m i j rfl (fun k => (f k).1) _ (injEnt h s) (by simp only [u,ea])
  · rw [neg_one_mul]
    exact ha.odd m i j rfl (fun k => (f k).1) _ (injEnt h s)
      (by simp only [u,ea]) (by simp only [v,eb])

private lemma exchange (ha : QuarterAngles o G) (l r : Dots V) (a b : V × Space)
    (h : Sep (l ++ a :: b :: r)) {p q : Bool} (hp : grade a.1 o p) (hq : grade b.1 o q) :
    dots G (l ++ a :: b :: r) = phase p q * dots G (l ++ b :: a :: r) := by
  have hs := sep_perm h ((List.Perm.swap b a r).append_left l)
  cases p
  · simpa [phase] using (direct ha l r a b h 1 (.inl ⟨hp,rfl⟩)).symm
  cases q
  · exact direct ha l r b a hs 1 (.inl ⟨hq,rfl⟩)
  · exact direct ha l r b a hs (-1) (.inr ⟨hq,hp,rfl⟩)

private lemma central : RightAngle (-1) (-1) := by
  have e : (-1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
  exact ⟨e, e, 1, fun y => by simp, fun μ ν => by by_cases h : μ = ν <;> simp [Matrix.one_apply,h]⟩

private lemma clean (ha : QuarterAngles o G) {v : V} {p : Bool} (h : grade v o p) :
    ∃ a, grade a o p ∧ IsNull G (o.star v - a) := by
  have e : IsConj (-1) (-1) := by ext i j; simp [Matrix.one_apply]
  have hn : IsNull G (o.star (o.par v) - o.par (o.star v)) := ha.star_rot _ _ _ _ central e e v
  obtain ⟨a,b,u,w,s⟩ := parts o (o.star v)
  cases p
  · refine ⟨a,u,?_⟩
    rw [show o.par v = v from h, s, map_add, show o.par a = a from u, show o.par b = -b from w] at hn
    rw [s, show a+b-a = (2:ℂ)⁻¹ • (a+b-(a + -b)) by module]
    intro k i z y hy
    rw [MultilinearMap.map_update_smul, hn k i z y hy, smul_zero]
  · refine ⟨b,w,?_⟩
    rw [show o.par v = -v from h, map_neg, s, map_add, show o.par a = a from u, show o.par b = -b from w] at hn
    rw [s, show a+b-b = (-(2:ℂ)⁻¹) • (-(a+b)-(a + -b)) by module]
    intro k i z y hy
    rw [MultilinearMap.map_update_smul, hn k i z y hy, smul_zero]

private lemma cleanBoth (l r : Dots V) (x y : Space) {a b c d : V}
    (h : Sep (l ++ (a,x) :: (b,y) :: r)) (ha : IsNull G (a-c)) (hb : IsNull G (b-d)) :
    dots G (l ++ (a,x) :: (b,y) :: r) = dots G (l ++ (c,x) :: (d,y) :: r) := by
  rw [replace _ _ _ ha h]
  simpa using replace (l ++ [(c,x)]) r y hb (sep_pos h (by simp))

private def Holds (o : Ops V) (G : Points V) (w : Dots V) :=
  conj (dots G w) = dots G (mirrored o w)

private lemma holdsAdd (l r : Dots V) (x : Space) (a b : V)
    (ha : Holds o G (l ++ (a,x) :: r)) (hb : Holds o G (l ++ (b,x) :: r)) :
    Holds o G (l ++ (a+b,x) :: r) := by
  unfold Holds at *
  rw [dotAdd,map_add,ha,hb]
  simp only [mirrored,List.map_append,List.map_cons,List.reverse_append,List.reverse_cons,map_add]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [dotAdd]

private lemma holdsSwap (ha : QuarterAngles o G) (l r : Dots V) (x y : Space) (a b : V)
    (h : Sep (l ++ (a,x) :: (b,y) :: r)) {p q : Bool} (hp : grade a o p) (hq : grade b o q)
    (hs : Holds o G (l ++ (b,y) :: (a,x) :: r)) :
    Holds o G (l ++ (a,x) :: (b,y) :: r) := by
  have e : Sep (mirrored o (l ++ (a,x) :: (b,y) :: r)) := by
    rw [Split.Sep,mirrored,List.pairwise_reverse,List.pairwise_map]
    exact h.imp fun ne eq => ne
      (((show Function.Involutive TargetReconstruction.flip from Rotation.Cone.flip_flip).injective eq).symm)
  obtain ⟨c,hc,ac⟩ := clean ha hp
  obtain ⟨d,hd,bd⟩ := clean ha hq
  unfold Holds at hs ⊢
  rw [exchange ha _ _ _ _ h hp hq,map_mul,hs]
  simp only [mirrored,List.map_append,List.map_cons,List.reverse_append,List.reverse_cons,
    List.append_assoc,List.cons_append,List.nil_append] at e ⊢
  have t := sep_perm e ((List.Perm.swap _ _ _).append_left _)
  rw [cleanBoth _ _ _ _ e bd ac, cleanBoth _ _ _ _ t ac bd,
    exchange ha _ _ (d,TargetReconstruction.flip y) (c,TargetReconstruction.flip x) (sep_pos e (by simp)) hd hc]
  cases p <;> cases q <;> simp [phase]

private def ready (o : Ops V) (G : Points V) (s : List ℝ) :=
  ∀ w : Dots V, (w.map fun e => e.2 3) = s → (w.map fun e => e.2 3).Nodup → Holds o G w

private lemma perm (ha : QuarterAngles o G) {a b : List ℝ} (h : a.Perm b) :
    ∀ s, ready o G (s ++ b) → ready o G (s ++ a) := by
  induction h with
  | nil => exact fun _ e => e
  | cons x _ ih =>
    intro s
    simpa using ih (s ++ [x])
  | trans _ _ u v => exact fun s h => u s (v s h)
  | swap x y t =>
    intro s u w e hw
    obtain ⟨l,r,rfl,el,er⟩ := List.map_eq_append_iff.mp e
    obtain ⟨⟨a,z⟩,r,rfl,rfl,er2⟩ := List.map_eq_cons_iff.mp er
    obtain ⟨⟨b,d⟩,r,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp er2
    have h (c f : V) : ((l ++ (c,z) :: (f,d) :: r).map fun e => e.2 3).Nodup := by
      simpa only [List.map_append,List.map_cons] using hw
    have one (c f : V) {p q} (hc : grade c o p) (hf : grade f o q) :
        Holds o G (l ++ (c,z) :: (f,d) :: r) := by
      refine holdsSwap ha _ _ _ _ _ _ ?_ hc hf (u _ (by simp [el]) ?_)
      · exact (List.pairwise_map.mp (h c f)).imp fun ne eq => ne (congrArg (· 3) eq)
      · exact ((List.Perm.swap _ _ _).append_left _ |>.map (fun e : V × Space => e.2 3)).nodup_iff.mp (h c f)
    have two (c : V) {p} (hc : grade c o p) :
        Holds o G (l ++ (c,z) :: (b,d) :: r) := by
      obtain ⟨f,g,hf,hg,eb⟩ := parts o b
      rw [eb, show l ++ (c,z) :: (f+g,d) :: r = (l ++ [(c,z)]) ++ (f+g,d) :: r by simp]
      apply holdsAdd
      · simpa using one c f hc hf
      · simpa using one c g hc hg
    obtain ⟨c,f,hc,hf,ea⟩ := parts o a
    rw [ea]
    exact holdsAdd _ _ _ _ _ (two c hc) (two f hf)

private lemma allOrders (ha : QuarterAngles o G) {w : Dots V}
    (hw : (w.map fun e => e.2 3).Nodup) : Holds o G w := by
  let s := w.map fun e => e.2 3
  let le := fun a b : ℝ => decide (b ≤ a)
  have u : (s.mergeSort le).Pairwise (fun a b => b ≤ a) := by
    simpa only [le,decide_eq_true_eq] using List.pairwise_mergeSort (le := le)
      (by simp [le]; exact fun _ _ _ h g => g.trans h)
      (by simp [le]; exact fun a b => le_total b a) s
  have h : ready o G (s.mergeSort le) := by
    intro v ev hv
    rw [← ev] at u
    have hdec : v.Pairwise (fun e f => f.2 3 < e.2 3) :=
      List.pairwise_map.mp ((u.and hv).imp fun h => h.1.lt_of_ne (Ne.symm h.2))
    have hy : StrictAnti (fun i => (v.get i).2 3) :=
      fun _ _ hij => List.pairwise_iff_get.mp hdec _ _ hij
    unfold Holds
    refine (ordered ha (y := fun i => (v.get i).2) (fun i => (v.get i).1) hy).trans ?_
    simpa only [List.ofFn_get] using (reflectedFn o G v.get).symm
  exact perm ha (List.mergeSort_perm s le).symm [] h w rfl hw

private lemma differentTimes (ha : QuarterAngles o G) (v : Fin k → V) (hy : Distinct y) :
    conj (G k y v) = G k (reflectedPoints y) (fun i => o.star (v i.rev)) := by
  have h := allOrders ha (w := List.ofFn fun i => (v i,y i))
    (List.pairwise_map.mpr (List.pairwise_ofFn.mpr fun _ _ hij => hy.ne hij.ne))
  rw [Holds,dots_fn,reflectedFn] at h
  exact h

end Reflection

theorem reflectNode : ReflectNode := by
  intro V _ _ o G ha k x v hx
  simp only [flip_eq_mirror]
  have hc (u : Fin k → V) {y : Fin k → Space} (hy : Function.Injective y) :
      ContinuousAt (fun z => G k z u) y :=
    (ha.smooth k u).continuousOn.continuousAt ((inj_open k).mem_nhds hy)
  have hi : Function.Injective (reflectedPoints x) :=
    (mirror 3).injective.comp (hx.comp Fin.rev_injective)
  have hr : Continuous (reflectedPoints (k := k)) :=
    continuous_pi fun i => (mirror 3).continuous.comp (continuous_apply i.rev)
  refine Periodic.Point.extend (.refl ℝ Space) x
    (F := fun y => conj (G k y v))
    (H := fun y => G k (reflectedPoints y) (fun i => o.star (v i.rev)))
    (continuous_conj.continuousAt.comp (hc v hx))
    ((hc _ hi).comp hr.continuousAt) ?_
  exact fun _ hy _ => Reflection.differentTimes ha v hy

end
end TargetReconstruction.LabelTurns
