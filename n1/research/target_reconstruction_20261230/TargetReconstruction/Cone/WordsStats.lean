import TargetReconstruction.Cone.WordsBase

namespace TargetReconstruction.Cone
open Matrix Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace Words
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {k : ℕ} {x : Fin k → Space} {u : Fin k → V} {i j : Fin k}


-- Adapted from FluxInputs.EndsSwap, with the two statistics laws alone.
variable {y : Fin k → Space}

/-- Only an odd left neighbour changes the right label. -/
def twist (o : Ops V) (b : Bool) (v : V) := if b then o.par v else v

/-- The sign of a homogeneous element is encoded by its oddness. -/
def grade (o : Ops V) (b : Bool) (v : V) := o.par v = if b then -v else v

/-- An adjacent swap with a homogeneous field acts by parity on the other field. -/
theorem cross (E : RightAngles o G) (hy : Injective y) (ij : i.val + 1 = j.val)
    (v : Fin k → V) (b : Bool) (hv : grade o b (v i)) :
    G k y v = G k (y ∘ Equiv.swap i j)
      (update v j (twist o b (v j)) ∘ Equiv.swap i j) := by
  cases b
  · simp only [twist, Bool.false_eq_true, if_false, update_eq_self]
    exact (E.even k i j ij v y hy hv).symm
  have ne : i ≠ j := by omega
  have sw (x : V) : update v j x ∘ Equiv.swap i j = update (v ∘ Equiv.swap i j) i x := by
    funext n
    by_cases e : n = i
    · simp [e]
    have h : Equiv.swap i j n ≠ j := fun a => e ((Equiv.swap i j).injective (a.trans (by simp)))
    simp [e,h]
  let u := update v j (v j + o.par (v j))
  let w := update v j (v j - o.par (v j))
  have a := E.even k i j ij (u ∘ Equiv.swap i j) (y ∘ Equiv.swap i j)
    (hy.comp (Equiv.swap _ _).injective) (by simp [u, twice, add_comm])
  have c := E.odd k i j ij w y hy (by simpa [w,ne] using (show o.par (v i) = -v i from hv))
    (by simp [w, twice])
  have ss : Equiv.swap i j ∘ Equiv.swap i j = id := by ext; simp
  rw [comp_assoc,comp_assoc,ss,comp_id,comp_id] at a
  have e : update (v ∘ Equiv.swap i j) i (v j) = v ∘ Equiv.swap i j := by simp
  simp only [u,w,twist,if_true,sw,MultilinearMap.map_update_add,MultilinearMap.map_update_sub,
    update_eq_self,e] at a c ⊢
  linear_combination (a + c) / 2


theorem splitGrade (o : Ops V) (F : V → ℂ) (ha : ∀ v w, F (v+w) = F v + F w)
    (hg : ∀ v b, grade o b v → F v = 0) (v : V) : F v = 0 := by
  have e := hg (v + o.par v) false (by simp [grade,twice,add_comm])
  have a := hg (v + -o.par v) true (by simp [grade,twice,add_comm])
  have h := ha (v + o.par v) (v + -o.par v)
  rw [e,a,show v + o.par v + (v + -o.par v) = v+v by abel,ha] at h
  linear_combination h / 2

-- The projection makes parity commute with the adjoint exactly.
def adj (o : Ops V) : V →ₛₗ[starRingEnd ℂ] V :=
  (2:ℂ)⁻¹ • (o.star + o.par.comp (o.star.comp o.par))

theorem adjPar (o : Ops V) (v : V) : adj o (o.par v) = o.par (adj o v) := by
  simp [adj,twice,add_comm]

theorem adjEq (E : RightAngles o G) (v : V) : IsNull G (adj o v - o.star v) := by
  intro k i w y hy
  have e := eqSlot (starPar E (o.par v)) hy i w
  rw [twice] at e
  simp only [adj, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
    MultilinearMap.map_update_sub, MultilinearMap.map_update_smul, MultilinearMap.map_update_add, smul_eq_mul, ← e]
  ring

theorem realSwap (E : RightAngles o G) (hx : Injective x) (ij : i.val + 1 = j.val)
    (h : ∀ u, G k (mirror flip (x ∘ Equiv.swap i j)) (mirror (adj o) u) =
      conj (G k (x ∘ Equiv.swap i j) u)) (v : Fin k → V) :
    G k (mirror flip x) (mirror (adj o) v) = conj (G k x v) := by
  have step (u : Fin k → V) (b : Bool) (hu : grade o b (u i)) :
      G k (mirror flip x) (mirror (adj o) u) = conj (G k x u) := by
    let s := Equiv.swap j.rev i.rev
    let w := mirror (adj o) u
    let z := mirror flip x
    have hs : j.rev.val + 1 = i.rev.val := by simp [Fin.rev]; omega
    have hg : grade o b ((w ∘ s) j.rev) := by
      cases b <;> simp [grade] at hu <;> simp [w,s,mirror,grade,← adjPar,hu]

    have ss : s ∘ s = id := by ext; simp [s]
    have et : adj o (twist o b (u j)) = twist o b (adj o (u j)) := by cases b <;> simp [twist,adjPar]
    rw [cross E hx ij _ b hu, ← h, mirSwap,mirSwap,mirUpdate,et]
    change G k z w = G k (z ∘ s) (update w j.rev (twist o b (adj o (u j))) ∘ s)
    let v' := update w j.rev (twist o b (adj o (u j))) ∘ s
    have ne : i.rev ≠ j.rev := by omega
    have he : grade o b (v' j.rev) := by simpa [v',s,ne] using hg
    have e := cross E ((flipInj hx).comp s.injective) hs _ b he
    have ev : update v' i.rev (twist o b (v' i.rev)) = w ∘ s := by
      have hv : v' i.rev = twist o b (adj o (u j)) := by simp [v',s]
      rw [hv,show twist o b (twist o b (adj o (u j))) = (w ∘ s) i.rev by
        cases b <;> simp [twist,twice,s,w,mirror]]
      funext n
      by_cases hn : n = i.rev
      · simp [hn]
      have nn : s n ≠ j.rev := fun h' => hn (s.injective (h'.trans (by simp [s])))
      simp [hn,v',nn]
    change G k (z ∘ s) v' = G k ((z ∘ s) ∘ s) (update v' i.rev (twist o b (v' i.rev)) ∘ s) at e
    rw [ev,comp_assoc,ss,comp_id,comp_assoc,ss,comp_id] at e
    exact e.symm
  let F (a : V) := G k (mirror flip x) (mirror (adj o) (update v i a)) - conj (G k x (update v i a))
  have ha : ∀ a b, F (a+b) = F a + F b := by
    intro a b
    simp only [F,mirUpdate,map_add,MultilinearMap.map_update_add]
    ring
  simpa [F,sub_eq_zero] using splitGrade o F ha
    (fun a b hb => sub_eq_zero.mpr (step (update v i a) b (by simpa using hb))) (v i)
@[local simp] theorem one_ne : (1:ℂ) ≠ -1 := by norm_num

def sign (s t : ℂ) : ℂ := if s = -1 ∧ t = -1 then -1 else 1

def homogeneous (o : Ops V) (s : ℂ) (e : V × Space) : Prop :=
  (s = 1 ∨ s = -1) ∧ o.par e.1 = s • e.1

theorem signedSwap (E : RightAngles o G) (hx : Injective x) (ij : i.val + 1 = j.val)
    {s t : ℂ} (hs : homogeneous o s (u i,x i)) (ht : homogeneous o t (u j,x j)) :
    G k (x ∘ Equiv.swap i j) (u ∘ Equiv.swap i j) = sign s t * G k x u := by
  obtain ⟨rfl|rfl,h⟩ := hs
  · simpa [sign] using E.even k i j ij u x hx (by simpa using h)
  obtain ⟨rfl|rfl,g⟩ := ht
  · have a := E.even k i j ij (u ∘ Equiv.swap i j) (x ∘ Equiv.swap i j)
      (hx.comp (Equiv.swap _ _).injective) (by simpa using g)
    have ss : Equiv.swap i j ∘ Equiv.swap i j = id := by ext; simp
    simpa [comp_assoc,ss,sign] using a.symm
  simpa [sign] using E.odd k i j ij u x hx (by simpa using h) (by simpa using g)

omit [AddCommGroup V] [Module ℂ V] in
theorem swapList (a d : PWord V) (e f : V × Space) :
    let w := a ++ e :: f :: d
    let i : Fin w.length := ⟨a.length, by simp [w]⟩
    let j : Fin w.length := ⟨a.length+1, by simp [w]⟩
    w.get i = e ∧ w.get j = f ∧ List.ofFn (w.get ∘ Equiv.swap i j) = a ++ f :: e :: d := by
  intro w i j
  have he : w.get i = e := by simp [w,i,List.getElem_append_right]
  have hf : w.get j = f := by simp [w,j,List.getElem_append_right]
  refine ⟨he,hf,List.ext_getElem (by simp [w,Nat.add_assoc]) ?_⟩
  intro n hn hn'
  rw [List.getElem_ofFn,Function.comp_apply]
  by_cases h : n = a.length
  · subst n
    change w.get (Equiv.swap i j i) = _
    rw [Equiv.swap_apply_left,hf]
    simp [List.getElem_append_right]
  by_cases g : n = a.length+1
  · subst n
    change w.get (Equiv.swap i j j) = _
    rw [Equiv.swap_apply_right,he]
    simp [List.getElem_append_right]
  rw [Equiv.swap_apply_of_ne_of_ne (by simp [i,h]) (by simp [j,g])]
  by_cases b : n < a.length
  · simp [w,List.getElem_append_left,b]
  have l : a.length ≤ n := by omega
  obtain ⟨m,hm⟩ : ∃ m, n-a.length = m+1+1 := ⟨n-a.length-2, by omega⟩
  simp [w,List.getElem_append_right,l,hm]

theorem adjacent (E : RightAngles o G) (a d : PWord V) {e f : V × Space} {s t : ℂ}
    (ha : Apart (a ++ e :: f :: d)) (he : homogeneous o s e) (hf : homogeneous o t f) :
    corr G (a ++ f :: e :: d) = sign s t * corr G (a ++ e :: f :: d) := by
  let w := a ++ e :: f :: d
  let i : Fin w.length := ⟨a.length, by simp [w]⟩
  let j : Fin w.length := ⟨a.length+1, by simp [w]⟩
  obtain ⟨h,g,r⟩ := swapList a d e f
  rw [← r]
  let v := w.get ∘ Equiv.swap i j
  change corr G (pack (fun n => (v n).1) (fun n => (v n).2)) = _
  rw [corrPack]
  exact signedSwap (i := i) (j := j) (u := fun n => (w.get n).1) E (inj w ha) rfl
    (show homogeneous o s (w.get i) by rw [show w.get i = e from h]; exact he)
    (show homogeneous o t (w.get j) by rw [show w.get j = f from g]; exact hf)

theorem evenPerm (E : RightAngles o G) {w w' : PWord V} (p : w.Perm w') :
    ∀ a : PWord V, Apart (a ++ w) → (∀ e ∈ w, o.par e.1 = e.1) →
      corr G (a ++ w') = corr G (a ++ w) := by
  induction p with
  | nil => intros; rfl
  | cons e _ ih =>
    intro a ha h
    simpa using ih (a ++ [e]) (by simpa using ha) (fun f hf => h f (by simp [hf]))
  | swap e f d =>
    intro a ha h
    simpa [sign] using adjacent E a d ha (s := 1) (t := 1)
      ⟨Or.inl rfl,by simpa using h f (by simp)⟩ ⟨Or.inl rfl,by simpa using h e (by simp)⟩
  | trans p _ ih ih' =>
    intro a ha h
    exact (ih' a (((p.append_left a).map Prod.snd).nodup_iff.mp ha)
      (fun e he => h e (p.mem_iff.mpr he))).trans (ih a ha h)

theorem casesParity {e : V × Space} {w : PWord V} {s : ℂ} (h : Parity o s (e :: w)) :
    ∃ t r, homogeneous o t e ∧ Parity o r w ∧ s = t*r := by
  obtain ⟨l,h,rfl⟩ := h
  cases h with
  | cons a b => exact ⟨_,_,a,⟨_,b,rfl⟩,rfl⟩

theorem signs {s : ℂ} {w : PWord V} (h : Parity o s w) : s = 1 ∨ s = -1 := by
  obtain ⟨l,h,rfl⟩ := h
  induction h with
  | nil => simp
  | cons a _ ih => rcases a.1 with rfl|rfl <;> rcases ih with h|h <;> simp [h]

theorem signMul {s t r : ℂ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hr : r = 1 ∨ r = -1) :
    sign s (t*r) = sign s t * sign s r := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> rcases hr with rfl|rfl <;> simp [sign]

theorem oneBlock (E : RightAngles o G) {e : V × Space} {s t : ℂ} (he : homogeneous o s e)
    (a b d : PWord V) (hb : Parity o t b) (ha : Apart (a ++ e :: (b ++ d))) :
    corr G (a ++ b ++ e :: d) = sign s t * corr G (a ++ e :: (b ++ d)) := by
  induction b generalizing a t with
  | nil =>
    obtain ⟨l,h,rfl⟩ := hb
    cases h
    simp [sign]
  | cons f b ih =>
    obtain ⟨t,r,hf,htail,rfl⟩ := casesParity hb
    have hp := (((List.Perm.swap f e (b ++ d)).append_left a).map Prod.snd).nodup_iff.mp ha
    have h := ih (a ++ [f]) htail (by simpa [Apart,places] using hp)
    simp only [List.append_assoc,List.cons_append,List.nil_append] at h ⊢
    rw [h,adjacent E a (b ++ d) ha he hf,signMul he.1 hf.1 (signs htail)]
    ring

theorem blocks (E : RightAngles o G) (a b c d : PWord V) (s t : ℂ)
    (ha : Apart (a ++ b ++ c ++ d)) (hb : Parity o s b) (hc : Parity o t c) :
    corr G (a ++ c ++ b ++ d) = sign s t * corr G (a ++ b ++ c ++ d) := by
  induction b generalizing a s with
  | nil =>
    obtain ⟨l,h,rfl⟩ := hb
    cases h
    simp [sign]
  | cons e b ih =>
    obtain ⟨s,r,he,htail,rfl⟩ := casesParity hb
    have h := ih (a ++ [e]) r (by simpa using ha) htail
    have p : (b ++ c).Perm (c ++ b) := List.perm_append_comm
    have hp := ((((p.append_right d).cons e).append_left a).map Prod.snd).nodup_iff.mp (by
      simpa [Apart,places] using ha)
    have h' := oneBlock E he a c (b ++ d) hc (by simpa [Apart,places] using hp)
    simp only [List.append_assoc,List.cons_append,List.nil_append] at h h' ⊢
    rw [h',h,← mul_assoc]
    have sc (u v : ℂ) : sign u v = sign v u := by simp [sign,and_comm]
    rw [sc s t,sc r t,sc (s*r) t,signMul (signs hc) he.1 (signs htail)]

end Words
end
end TargetReconstruction.Cone
