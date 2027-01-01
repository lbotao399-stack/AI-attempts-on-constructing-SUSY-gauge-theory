import TargetGenerationWords.Slots

/-! An odd letter passing an arbitrary word acts by the central parity on that word. No homogeneity assumption is imposed on the spectators. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
   {S : ℕ → Word V → ℂ} {d : ℕ → ℝ} {W : Word V → ℂ}
theorem odd_first (h : PeriodicLaws o d S) (l : Limits S W) {u w : Word V}
    {e : V × Test} {y : V} {f : Test} (b : Disjoined (u ++ e :: (y,f) :: w))
    (he : o.par e.1 = -e.1) :
    W (u ++ e :: (y,f) :: w) = W (u ++ (o.par y,f) :: e :: w) := by
  have z : Disjoined (u ++ (y,f) :: e :: w) := by
    exact by_tests b (by
      simp only [List.map_append,List.map_cons]
      exact (List.Perm.swap _ _ _).append_left _)
  have v : Disjoined ((u ++ [e]) ++ (y,f) :: w) := by simpa using b
  have a := two_parts o (A := insertLabel (laws h l) v)
    (B := (insertLabel (laws h l) z).comp o.par) y fun x hx => by
      have q := odd_pair h l (u := u) (e := e) (y := x) (f := f) (w := w)
        (by_tests b (by simp)) he hx
      simpa only [insertLabel,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
        List.append_assoc,List.singleton_append] using q
  simpa only [insertLabel,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
    List.append_assoc,List.singleton_append] using a

theorem pass_even (h : PeriodicLaws o d S) (l : Limits S W) {e : V × Test}
    (he : o.par e.1 = e.1) (w : Word V) {u : Word V} (b : Disjoined (u ++ e :: w)) :
    W (u ++ e :: w) = W (u ++ w ++ [e]) := by
  induction w generalizing u with
  | nil => simp
  | cons x w ih =>
    rw [exchange h l b he]
    have z : Disjoined (u ++ x :: e :: w) := by
      apply by_tests b
      simp only [List.map_append,List.map_cons]
      exact (List.Perm.swap _ _ _).append_left _
    simpa using ih (u := u ++ [x]) (by simpa using z)

theorem pass_odd (h : PeriodicLaws o d S) (l : Limits S W) {e : V × Test}
    (he : o.par e.1 = -e.1) (w : Word V) {u : Word V} (b : Disjoined (u ++ e :: w)) :
    W (u ++ e :: w) = W (u ++ signs o w ++ [e]) := by
  induction w generalizing u with
  | nil => simp [signs]
  | cons x w ih =>
    rcases x with ⟨x,f⟩
    rw [odd_first h l b he]
    have z : Disjoined (u ++ (o.par x,f) :: e :: w) := by
      apply by_tests b
      simp only [List.map_append,List.map_cons]
      exact (List.Perm.swap _ _ _).append_left _
    simpa [signs] using ih (u := u ++ [(o.par x,f)]) (by simpa using z)

end
end TargetGenerationWords

#print axioms TargetGenerationWords.odd_first
#print axioms TargetGenerationWords.pass_even
#print axioms TargetGenerationWords.pass_odd
