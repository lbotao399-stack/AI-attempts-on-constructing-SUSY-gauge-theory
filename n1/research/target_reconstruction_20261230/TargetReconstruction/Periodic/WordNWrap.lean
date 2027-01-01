import TargetReconstruction.Periodic.WordNLabels

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace WordN


theorem period_induction (F : Index → ℝ) (h : ∀ n j, F (n + Pi.single j 1) = F n)
    (n : Index) : F n = F 0 := by
  have step (m : Index) (j : Fin 4) (k : ℤ) : F (m + Pi.single j k) = F m := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [Pi.single_add, ← add_assoc, h, ih]
    | pred k ih =>
      rw [← h (m + _ ) j, add_assoc, ← Pi.single_add, sub_add_cancel, ih]
  have allSteps (s : Finset (Fin 4)) : F (∑ j ∈ s, Pi.single j (n j)) = F 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.sum_insert hj, add_comm, step, ih]
  have he : (∑ j, Pi.single j (n j) : Index) = n := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  exact he ▸ allSteps Finset.univ

variable {D δ : ℝ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {d : ℕ → ℝ} {S : ℕ → Word V → ℂ} {i : ℕ}


def readField (o : Ops V) (a : Label V × Test) : V × Test := (rho o a.1,a.2)

def corr (o : Ops V) (s : Word V → ℂ) (w : Word (Label V)) :=
  ‖s (w.map (readField o))‖

theorem nice_read {w : Word (Label V)} (hw : Nice D δ w) :
    Nice D δ (w.map (readField o)) := nice_map hw _ (fun _ => Set.Subset.refl _)

theorem perm (h : PeriodicLaws o d S) {w w' : Word (Label V)} (hp : w.Perm w')
    (hd : 0 < δ) (p : Word (Label V)) (hw : Nice (d i) δ (p ++ w)) :
    corr o (S i) (p ++ w') = corr o (S i) (p ++ w) := by
  induction hp generalizing p with
  | nil => rfl
  | cons e _ ih =>
    simpa using ih (p ++ [e]) (by simpa using hw)
  | trans hp _ ih jh => exact (jh p (nice_perm hw (hp.append_left _))).trans (ih p hw)
  | swap a b w =>
    have hs := sep hd (nice_read (o := o) hw)
    have ht := sep hd (nice_read (o := o) (nice_perm hw ((List.Perm.swap a b w).append_left p)))
    simp only [corr, List.map_append, List.map_cons] at hs ht ⊢
    rcases homog o b.1 with hb | hb
    · rw [h.even i _ _ _ _ hs hb]
    rcases homog o a.1 with ha | ha
    · rw [h.even i _ _ _ _ ht ha]
    · rw [h.odd i _ _ _ _ hs hb ha, norm_neg]

theorem seam (h : PeriodicLaws o d S) {u w : Word V} {v : V} {f : Test}
    (hv : Homog o v) (hs : Separate (d i) (u ++ (v,f) :: w)) (n : Index) :
    ‖S i (u ++ (v,shift (vec (d i) n) f) :: w)‖ = ‖S i (u ++ (v,f) :: w)‖ := by
  let F : Index → ℝ := fun m => ‖S i (u ++ (v,shift (vec (d i) m) f) :: w)‖
  have step (m : Index) (j : Fin 4) : F (m + Pi.single j 1) = F m := by
    have he : vec (d i) (Pi.single j 1) = d i • EuclideanSpace.single j 1 := by
      ext k
      by_cases hk : k = j <;> simp [vec_apply, hk]
    have ht := sep_slot (v' := v) m hs
    unfold F
    rw [h.seam i _ _ j _ _ _ ht (by
      intro x
      rw [shift_apply, shift_apply, vec_add, he, add_sub_add_right_eq_sub])]
    change ‖slot h ht (o.par v)‖ = ‖slot h ht v‖
    rcases hv with hv|hv <;> simp [hv]
  simpa [F,vec_zero,show shift 0 f = f by ext; simp [shift_apply]] using period_induction F step n

def move (a : Space) (e : V × Test) : V × Test := (e.1,shift a e.2)

omit [AddCommGroup V] [Module ℂ V] in
theorem translated (a : Space) {w : Word V} (hs : Separate D w) : Separate D (w.map (move a)) := by
  obtain ⟨ε,hε,hc,hs⟩ := hs
  refine ⟨ε,hε,?_,?_⟩
  · simp only [List.forall_mem_map]
    exact fun e he => compact_shift a (hc e he)
  · rw [List.pairwise_map]
    refine hs.imp fun {e f} h x hx y hy n => ?_
    have := h _ (shift_supp (a := a) hx) _ (shift_supp (a := a) hy) n
    rwa [sub_sub_sub_cancel_right] at this

theorem wrap_aux (h : PeriodicLaws o d S) (a : Space) {w w' : Word (Label V)}
    (hr : List.Forall₂ (fun e e' => ∃ n : Index, ShiftOf (a + vec (d i) n) e e') w w')
    (p : Word V) (hs : Separate (d i) (p ++ (w.map (readField o)).map (move a))) :
    ‖S i (p ++ w'.map (readField o))‖ = ‖S i (p ++ (w.map (readField o)).map (move a))‖ := by
  induction hr generalizing p with
  | nil => rfl
  | @cons e e' w w' r _ ih =>
    obtain ⟨n,hl,hf⟩ := r
    have eq : readField o e' = (rho o e.1,shift (vec (d i) n) (shift a e.2)) := by
      refine Prod.ext (congrArg (rho o) hl) ?_
      change e'.2 = shift _ _
      ext x
      rw [shift_apply, shift_apply, ← hf (x - vec (d i) n - a)]
      congr 1; abel
    simp only [List.map_cons, eq] at hs ⊢
    refine Eq.trans ?_ (seam h (homog o e.1) (f := shift a e.2) hs n)
    simpa using ih (p ++ [(rho o e.1,shift (vec (d i) n) (shift a e.2))])
      (by simpa using! sep_slot (v' := rho o e.1) n hs)

theorem wrap (h : PeriodicLaws o d S) (a : Space) {w w' : Word (Label V)}
    (hd : 0 < δ) (hw : Nice (d i) δ w)
    (hr : List.Forall₂ (fun e e' => ∃ n : Index, ShiftOf (a + vec (d i) n) e e') w w') :
    corr o (S i) w' = corr o (S i) w := by
  have hs := sep hd (nice_read (o := o) hw)
  have he := h.translation i a _ ((w.map (readField o)).map (move a)) hs (by
    generalize w.map _ = l
    induction l with
    | nil => exact .nil
    | cons e l ih => exact .cons ⟨rfl,fun x => by simp [move, shift_apply]⟩ ih)
  exact (wrap_aux h a hr [] (translated a hs)).trans (congrArg norm he)

end WordN
end
end TargetReconstruction.Periodic
