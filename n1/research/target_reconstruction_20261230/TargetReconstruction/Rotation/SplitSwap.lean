import TargetReconstruction.Rotation.SplitDots

/-! Adjacent exchanges for labels of definite parity. -/

namespace TargetReconstruction.Rotation.Split
open Matrix Complex MeasureTheory Filter Paper Tail
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}


lemma sep_pos {w v : Dots V} (h : Sep w) (e : w.map Prod.snd = v.map Prod.snd) : Sep v := by
  have a : (v.map Prod.snd).Nodup := e ▸ (show (w.map Prod.snd).Nodup from List.pairwise_map.mpr h)
  exact List.pairwise_map.mp a

lemma sep_perm {w v : Dots V} (h : Sep w) (e : w.Perm v) : Sep v :=
  List.pairwise_map.mp ((e.map Prod.snd).nodup_iff.mp (List.pairwise_map.mpr h))

private lemma direct (ha : RightAngles o G) (l r : Dots V) (a b : V × Space)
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

def grade (a : V) (o : Ops V) (p : Bool) := o.par a = if p then -a else a

def phase (p q : Bool) : ℂ := if p && q then -1 else 1

private lemma swap (ha : RightAngles o G) (l r : Dots V) (a b : V × Space)
    (h : Sep (l ++ a :: b :: r)) {p q : Bool} (hp : grade a.1 o p) (hq : grade b.1 o q) :
    dots G (l ++ a :: b :: r) = phase p q * dots G (l ++ b :: a :: r) := by
  have hs := sep_perm h ((List.Perm.swap b a r).append_left l)
  cases p
  · simpa [phase] using (direct ha l r a b h 1 (.inl ⟨hp,rfl⟩)).symm
  cases q
  · exact direct ha l r b a hs 1 (.inl ⟨hq,rfl⟩)
  · exact direct ha l r b a hs (-1) (.inr ⟨hq,hp,rfl⟩)

private lemma involPar (o : Ops V) (v : V) : o.par (o.par v) = v := by
  rw [Ops.par, ← Module.End.mul_apply, ← map_mul]
  simp [Prod.mk_mul_mk, ← Prod.one_eq_mk]

lemma parts (o : Ops V) (v : V) : ∃ a b, grade a o false ∧ grade b o true ∧ v = a+b := by
  refine ⟨(2:ℂ)⁻¹ • (v + o.par v), (2:ℂ)⁻¹ • (v - o.par v), ?_, ?_, ?_⟩
  · simp [grade, involPar, add_comm]
  · simp [grade, involPar, ← smul_neg]
  · module

private lemma clean (ha : RightAngles o G) {v : V} {p : Bool} (h : grade v o p) :
    ∃ a, grade a o p ∧ IsNull G (o.star v - a) := by
  have e : IsConj (-1) (-1) := by ext i j; simp [Matrix.one_apply]
  have hn : IsNull G (o.star (o.par v) - o.par (o.star v)) := ha.star_rot _ _ _ _ e e v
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

def probe (o : Ops V) (G : Points V) (w : Dots V) (v : {v : Dots V // Past' v}) : ℂ × ℂ :=
  (dots G (mirrored o v.val ++ w), conj (dots G (mirrored o w ++ v.val)))

lemma probeAdd (o : Ops V) (G : Points V) (l r : Dots V) (x : Space) (a b : V) :
    probe o G (l ++ (a+b,x) :: r) =
      probe o G (l ++ (a,x) :: r) + probe o G (l ++ (b,x) :: r) := by
  funext v
  simp only [probe, Pi.add_apply, Prod.mk_add_mk, mirrored, List.map_append,
    List.map_cons, List.reverse_append, List.reverse_cons, map_add]
  rw [← List.append_assoc, ← List.append_assoc (List.reverse _), ← List.append_assoc (List.reverse _)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  simp only [← List.append_assoc, dotAdd, map_add]


private lemma cleanBoth (l r : Dots V) (x y : Space) {a b c d : V}
    (h : Sep (l ++ (a,x) :: (b,y) :: r)) (ha : IsNull G (a-c)) (hb : IsNull G (b-d)) :
    dots G (l ++ (a,x) :: (b,y) :: r) = dots G (l ++ (c,x) :: (d,y) :: r) := by
  rw [replace _ _ _ ha h]
  simpa using replace (l ++ [(c,x)]) r y hb (sep_pos h (by simp))

lemma probeSwap (ha : RightAngles o G) (l r : Dots V) (x y : Space) (a b : V)
    (h : Past' (l ++ (a,x) :: (b,y) :: r)) {p q : Bool} (hp : grade a o p) (hq : grade b o q) :
    probe o G (l ++ (a,x) :: (b,y) :: r) =
    phase p q • probe o G (l ++ (b,y) :: (a,x) :: r) := by
  funext v
  apply Prod.ext
  · have e := separated (o := o) v.property h
    rw [← List.append_assoc] at e
    simpa [probe, smul_eq_mul] using swap ha _ _ _ _ e hp hq
  · have e := separated (o := o) h v.property
    obtain ⟨c,hc,ac⟩ := clean ha hp
    obtain ⟨d,hd,bd⟩ := clean ha hq
    simp only [probe, Pi.smul_apply, Prod.smul_snd, smul_eq_mul, mirrored, List.map_append,
      List.map_cons, List.reverse_append, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append] at e ⊢
    have t := sep_perm e ((List.Perm.swap _ _ _).append_left _)
    rw [cleanBoth _ _ _ _ e bd ac, cleanBoth _ _ _ _ t ac bd,
      swap ha _ _ _ _ (sep_pos e (by simp)) hd hc, map_mul]
    cases p <;> cases q <;> simp [phase]


end
end TargetReconstruction.Rotation.Split
