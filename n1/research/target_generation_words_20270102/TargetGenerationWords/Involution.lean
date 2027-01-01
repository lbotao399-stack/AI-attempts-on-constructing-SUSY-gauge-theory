import TargetGenerationWords.Half

/-! Double reflection is exact on separated readings. Its equality on the abstract label space is not needed. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction TargetReconstruction.Periodic.WordN
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
   {S : ℕ → Word V → ℂ} {d : ℕ → ℝ} {W : Word V → ℂ}
theorem twice_at (h : PeriodicLaws o d S) (l : Limits S W) {u w : Word V}
    {x : V} {f : Test} (b : Disjoined (u ++ (x,f) :: w)) :
    W (u ++ (o.star (o.star x),f) :: w) = W (u ++ (x,f) :: w) := by
  have p : Disjoined (u ++ (o.star (o.star x) - x,f) :: w) :=
    by_tests b (by simp)
  have a : W (u ++ (o.star (o.star x) - x,f) :: w) = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (l _ p) tendsto_const_nhds
    exact (TargetLabelMotion.eventual_separation h.periods p).mono fun i hi =>
      h.star_star i x u w f hi
  change insertLabel (laws h l) b (o.star (o.star x) - x) = 0 at a
  rw [map_sub] at a
  exact sub_eq_zero.mp a

theorem twice_in (h : PeriodicLaws o d S) (l : Limits S W) (v : Word V) {u w : Word V}
    (b : Disjoined (u ++ v ++ w)) :
    W (u ++ rf o (rf o v) ++ w) = W (u ++ v ++ w) := by
  rw [mirror_twice]
  induction v generalizing u with
  | nil => rfl
  | cons x v ih =>
    rcases x with ⟨x,f⟩
    have z : Disjoined ((u ++ [(o.star (o.star x),f)]) ++ v ++ w) := by
      apply by_tests b
      simp
    refine (show W _ = W ((u ++ [(o.star (o.star x),f)]) ++ v ++ w) from ?_).trans ?_
    · simpa using ih z
    · simpa using twice_at h l (u := u) (x := x) (f := f) (w := v ++ w) (by simpa using b)

theorem reflect_gram (h : PeriodicLaws o d S) (l : Limits S W) {u w : Word V}
    (a : future u) (b : future w) :
    W (rf o (rf o u) ++ rf o w) = W (u ++ rf o w) :=
  twice_in h l u (u := []) (join a (to_past o b))

end
end TargetGenerationWords

#print axioms TargetGenerationWords.twice_at
#print axioms TargetGenerationWords.twice_in
#print axioms TargetGenerationWords.reflect_gram
