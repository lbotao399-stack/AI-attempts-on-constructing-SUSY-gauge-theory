import TargetGenerationWords.Parity
import TargetReconstruction.Words.Law

/-! Local label linearity and the two exchanges on the limiting functional. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
   {S : ℕ → Word V → ℂ} {d : ℕ → ℝ} {W : Word V → ℂ}
theorem laws (h : PeriodicLaws o d S) (l : Limits S W) : Words.SmearedLaws W :=
  (Words.lawNode V o W d S h l).1

def insertLabel (a : Words.SmearedLaws W) {u w : Word V} {x : V} {f : Test}
    (b : Disjoined (u ++ (x,f) :: w)) : V →ₗ[ℂ] ℂ where
  toFun y := W (u ++ (y,f) :: w)
  map_add' y z := by simpa using a.linear_label u w 1 y z f (by_tests b (by simp))
  map_smul' c y := by
    have ht := a.linear_label u w 1 0 0 f (by_tests b (by simp))
    simp at ht
    simpa [ht] using a.linear_label u w c y 0 f (by_tests b (by simp))

theorem two_parts (o : Ops V) {A B : V →ₗ[ℂ] ℂ} (v : V)
    (k : ∀ x, Homog o x → A x = B x) : A v = B v := by
  rw [← parts o v, map_add, map_add, k _ (homog_part o false v), k _ (homog_part o true v)]

theorem exchange (h : PeriodicLaws o d S) (l : Limits S W) {u w : Word V}
    {e a : V × Test} (b : Disjoined (u ++ e :: a :: w)) (he : o.par e.1 = e.1) :
    W (u ++ e :: a :: w) = W (u ++ a :: e :: w) := by
  apply same_limit h l b (by_tests b (by
    simp only [List.map_append,List.map_cons]
    exact (List.Perm.swap _ _ _).append_left _))
  exact fun i hi => (h.even i u w e a hi he).symm

theorem odd_pair (h : PeriodicLaws o d S) (l : Limits S W) {u w : Word V}
    {e : V × Test} {y : V} {f : Test} (b : Disjoined (u ++ e :: (y,f) :: w))
    (he : o.par e.1 = -e.1) (hy : Homog o y) :
    W (u ++ e :: (y,f) :: w) = W (u ++ (o.par y,f) :: e :: w) := by
  have z : Disjoined (u ++ (y,f) :: e :: w) := by
    exact by_tests b (by
      simp only [List.map_append,List.map_cons]
      exact (List.Perm.swap _ _ _).append_left _)
  rcases hy with hy|hy
  · rw [hy]
    exact (exchange h l z hy).symm
  · have r : W (u ++ (y,f) :: e :: w) = -W (u ++ e :: (y,f) :: w) := by
      apply tendsto_nhds_unique_of_eventuallyEq (l _ z) (l _ b).neg
      exact (TargetLabelMotion.eventual_separation h.periods b).mono fun i hi =>
        h.odd i u w e (y,f) hi he hy
    rw [hy]
    change _ = insertLabel (laws h l) z (-y)
    rw [map_neg,show insertLabel (laws h l) z y = _ from r, neg_neg]

end
end TargetGenerationWords

#print axioms TargetGenerationWords.laws
#print axioms TargetGenerationWords.insertLabel
#print axioms TargetGenerationWords.two_parts
#print axioms TargetGenerationWords.exchange
#print axioms TargetGenerationWords.odd_pair
