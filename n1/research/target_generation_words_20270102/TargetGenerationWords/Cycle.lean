import TargetGenerationWords.Through

/-! Moving a prefix past the entire complement. Global evenness replaces its action on the complement by an action on the prefix alone. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
   {S : ℕ → Word V → ℂ} {d : ℕ → ℝ} {W : Word V → ℂ}
theorem cycle_one (h : PeriodicLaws o d S) (l : Limits S W) {x : V} {f : Test} {w : Word V}
    (hw : Disjoined ((x,f) :: w)) :
    W ((x,f) :: w) = W (w ++ [(o.par x,f)]) := by
  have a : Disjoined (w ++ [(x,f)]) := by
    apply by_tests hw
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact List.perm_append_comm (l₁ := [f])
  refine two_parts o (A := insertLabel (laws h l) (u := []) hw)
    (B := (insertLabel (laws h l) (u := w) (w := []) a).comp o.par) x ?_
  intro y hy
  change W ((y,f) :: w) = W (w ++ [(o.par y,f)])
  have z : Disjoined ([] ++ (y,f) :: w) := by apply by_tests hw; simp
  rcases hy with hy|hy
  · rw [hy]
    exact pass_even h l (e := (y,f)) hy w z
  · have p : Disjoined (signs o w ++ [(y,f)]) :=
      by_tests a (by simp [signs_tests])
    have q := pass_odd h l (e := (y,f)) hy w z
    rw [List.nil_append,List.nil_append,central h l p] at q
    have eq : signs o (signs o w ++ [(y,f)]) = signs o (signs o w) ++ [(o.par y,f)] :=
      List.map_append
    rwa [eq,signs_twice] at q

theorem cycle (h : PeriodicLaws o d S) (l : Limits S W) (u : Word V) {w : Word V}
    (hw : Disjoined (u ++ w)) : W (u ++ w) = W (w ++ signs o u) := by
  induction u generalizing w with
  | nil => simp [signs]
  | cons a u ih =>
    rcases a with ⟨x,f⟩
    rw [List.cons_append] at hw ⊢
    rw [cycle_one h l hw,List.append_assoc]
    have z : Disjoined (u ++ (w ++ [(o.par x,f)])) := by
      apply by_tests hw
      simp only [List.map_append,List.map_cons,List.map_nil, ← List.append_assoc]
      exact List.perm_append_comm (l₁ := [f])
    simpa [signs] using ih z

theorem sandwich (h : PeriodicLaws o d S) (l : Limits S W)
    {u v w : Word V} (hw : Disjoined (u ++ v ++ w)) :
    W (u ++ v ++ w) = W (v ++ (w ++ signs o u)) := by
  rw [List.append_assoc] at hw ⊢
  rw [cycle h l u hw,List.append_assoc]

end
end TargetGenerationWords

#print axioms TargetGenerationWords.cycle_one
#print axioms TargetGenerationWords.cycle
#print axioms TargetGenerationWords.sandwich
