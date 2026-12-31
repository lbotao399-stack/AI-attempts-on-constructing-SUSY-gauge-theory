import TargetWindowComparison.Join

/-! Applying the same reflected translate to every normalized test and label. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {m : ℕ}

def reflectedShift (d : ℝ) : Space ≃ₜ Space :=
  mirror.toHomeomorph.trans (Homeomorph.addLeft (d • time))

theorem shifted_preserves (d : ℝ) : MeasurePreserving (reflectedShift d) volume volume :=
  (measurePreserving_add_left volume (d • time)).comp mirror_preserves

theorem shifted_value (d : ℝ) (f : Test) (x : Space) :
    imageTest d f (reflectedShift d x) = conj (f x) := by
  change conj (f (flip (d • time + flip x - d • time))) = _
  rw [add_sub_cancel_left,involution]

def Chart.twoSides (a : Chart m) (d : ℝ) : Chart (m+m) where
  z := join a.z a.z
  e := join (fun i => (a.e i).trans (reflectedShift d)) a.e
  profile p := join (fun i => imageTest d (a.profile p i)) (a.profile p)
  preserves := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro i
      rw [join,Fin.append_left]
      exact (shifted_preserves d).comp (a.preserves _)
    · intro i
      rw [join,Fin.append_right]
      exact a.preserves _
  evaluates := by
    intro p i
    refine Fin.addCases ?_ ?_ i
    · intro i x
      simp only [join,Fin.append_left,Homeomorph.trans_apply,shifted_value,a.evaluates,
        Complex.conj_ofReal]
    · intro i x
      simp only [join,Fin.append_right,a.evaluates]

def extended (o : Ops V) (v u : Fin m → V) : Fin (m+m) → V :=
  join (fun i => o.star (v i)) u

theorem reflected_word (o : Ops V) (a : Chart m) (d : ℝ) (p : ℕ) (v : Fin m → V) :
    twice o d (word v (a.profile p)) = word (extended o v v) ((a.twoSides d).profile p) := by
  rw [extended,Chart.twoSides,join_word,twice]
  unfold word
  rw [List.map_ofFn]
  rfl

theorem scaled_word (o : Ops V) (a : Chart m) (d : ℝ) (p n : ℕ) (s : Scales)
    (v : Fin m → V) :
    twice o (d * s.r n) (word v (tests s n (a.profile p))) =
      word (extended o v v) (tests s n ((a.twoSides d).profile p)) := by
  have eq : tests s n ((a.twoSides d).profile p) =
      join (fun i => imageTest (d * s.r n) (pack s n (a.profile p i))) (tests s n (a.profile p)) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro i
      simp only [tests,Chart.twoSides,join,Fin.append_left,image_pack]
    · intro i
      simp only [tests,Chart.twoSides,join,Fin.append_right]
  rw [eq,extended,join_word,twice]
  unfold word
  rw [List.map_ofFn]
  rfl

end
end TargetReconstruction.ShortTest
