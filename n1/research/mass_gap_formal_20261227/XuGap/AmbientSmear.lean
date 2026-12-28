import XuGap.AmbientNet

/-!
# Every bounded observation of a single compact smear is local in an open neighborhood
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} {R : UnitResolution H} {F : ContinuumFields R ι}
    {O V : Set Momentum} {X Y : H →L[ℂ] H}

theorem commutesWithSet.adjoint {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (h : commutesWithSet M X) : commutesWithSet M (ContinuousLinearMap.adjoint X) := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  intro Y hy
  have a := congrArg star (h _ (star_mem (show Y ∈ M from hy))).eq
  rw [star_mul,star_mul,star_star] at a
  exact a.symm

variable (N : AmbientNet F)

theorem AmbientNet.reduces (i : ι) {f : SpaceTest} (hf : HasCompactSupport ⇑f)
    (o : IsOpen O) (hs : tsupport f ⊆ O) (h : commutesWithSet (N.alg O) X) :
    GraphComm R.dense {F.smear i f} X := by
  rintro A (rfl : A = _)
  exact ⟨N.affiliated i f hf O o hs X h,N.affiliated i f hf O o hs _ h.adjoint⟩

theorem AmbientNet.smeared (i : ι) {f : SpaceTest} (hf : HasCompactSupport ⇑f)
    (o : IsOpen O) (hs : tsupport f ⊆ O) (h : Observed R.dense {F.smear i f} X) :
    X ∈ N.alg O := by
  apply N.closed O o X
  intro Y hy
  exact ContinuousLinearMap.ext (h Y (N.reduces i hf o hs hy))

#print axioms XuGap.commutesWithSet.adjoint
#print axioms XuGap.AmbientNet.reduces
#print axioms XuGap.AmbientNet.smeared

end XuGap
