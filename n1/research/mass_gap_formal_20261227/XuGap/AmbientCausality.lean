import XuGap.AmbientSmear
import XuGap.AmbientTwist

/-!
# Pairwise spacelike neighborhoods suffice for the generated field algebras

Different pairs of compact supports can require different neighborhoods.
There is no lower bound on the distance between the two entire regions.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} {R : UnitResolution H} {F : ContinuumFields R ι}
    {O V : Set Momentum} {X Y : H →L[ℂ] H}
variable (N : AmbientNet F)

include N in
theorem AmbientNet.single_pair {i j : ι} {f g : SpaceTest}
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (h : apart (tsupport f) (tsupport g)) (hy : Observed R.dense {F.smear j g} Y) :
    GraphComm R.dense {F.smear i f} (F.grade.evenPart Y) ∧
    GraphComm R.dense {F.smear i f} (F.grade.sign * F.grade.oddPart Y) := by
  obtain ⟨U,W,u,w,a,b,k⟩ := apart_neighborhoods hf hg h
  have y := N.smeared j hg w b hy
  exact ⟨N.reduces i hf u a (fun _ hx => (N.twisted u w k hx y).1.symm),
    N.reduces i hf u a (fun _ hx => (N.twisted u w k hx y).2.symm)⟩

include N in
theorem AmbientNet.local_generator (h : apart O V) (hx : EvenAt F O X)
    {j : ι} {g : SpaceTest} (hg : HasCompactSupport ⇑g) (hs : tsupport g ⊆ V) :
    GraphComm R.dense {F.smear j g} X := by
  apply graphComm_of_observed
  intro Y hy
  have a : GraphComm R.dense (F.fields O) (F.grade.evenPart Y) := by
    rintro _ ⟨i,f,hf,hf',rfl⟩
    exact (N.single_pair (i := i) hf hg (apart_mono h hf' hs) hy).1 _ (mem_singleton _)
  have b : GraphComm R.dense (F.fields O) (F.grade.sign * F.grade.oddPart Y) := by
    rintro _ ⟨i,f,hf,hf',rfl⟩
    exact (N.single_pair (i := i) hf hg (apart_mono h hf' hs) hy).2 _ (mem_singleton _)
  have e : Commute X F.grade.sign := ContinuousLinearMap.ext (even_iff_observed.mp hx).2
  rw [← F.grade.parts Y]
  exact Commute.add_right (ContinuousLinearMap.ext (hx.observed _ a))
    (F.grade.twist_cancel e (ContinuousLinearMap.ext (hx.observed _ b)))

include N in
theorem AmbientNet.operator : OperatorLocality F := by
  intro O V h X hx
  rintro _ ⟨j,g,hg,hs,rfl⟩
  exact N.local_generator (j := j) h hx hg hs _ (mem_singleton _)

include N in
theorem AmbientNet.bounded : BoundedLocality F :=
  (bounded_iff_operator F).mpr N.operator

#print axioms XuGap.AmbientNet.single_pair
#print axioms XuGap.AmbientNet.local_generator
#print axioms XuGap.AmbientNet.operator
#print axioms XuGap.AmbientNet.bounded

end XuGap
