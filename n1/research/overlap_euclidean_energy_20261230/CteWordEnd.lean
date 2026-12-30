import CteWordClaim
import CteTransfer
import CteShift
import FdOsEnd
import FdTestEnd
import ToVTEnd
import UsEEnd

/-!
# Spectrum, normalized vacuum and the graph core before any field test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal
open OsReflection HeatCurve EuclideanEnergy
namespace CommonTime
variable {T : Theory}

open FieldReconstruction CommonReconstruction MixedVacuum
variable {L : Type} {R : Alphabet L} {M : Motion R} {S : Space (Word R)}

theorem words : WordClaim := by
  intro T L R M h S k n
  letI := S.normed
  letI := S.inner
  letI := S.complete
  intro P U u J v tr
  obtain ⟨c,f,B,d,j⟩ := transfer (T := T) u.1 J tr
  obtain ⟨C,a,b⟩ := shift u
  have g := os_core B M C S k a P J b (fun t _ => j t)
  have unit : ‖(T.Ω : T.H)‖ = 1 := by rw [← v,J.norm_map,n.1]
  have fixed : ∀ t, 0 < t → transported (T := T) P J t T.Ω = (T.Ω : T.H) := by
    intro t _
    change J (P t.toNNReal (J.symm (T.Ω : T.H))) = _
    rw [← v,J.symm_apply_apply,u.2.2.1]
  refine ⟨unit,EuclideanEnergy.vacuum c T.Ω fixed,f,c,⟨B,d⟩,g,?_⟩
  obtain ⟨F,e,dense,core⟩ := g.2.2.2
  refine ⟨F,e,dense,core,?_⟩
  intro x y s m
  obtain ⟨_,z⟩ := OSInsertion.word_tests R h S k J B _ d v x
  obtain ⟨hs,hm,hl,hp⟩ := FieldReconstruction.word_tests F
  have a : Tests T (transported (T := T) P J) (fun w => J (vector S w))
      (Submodule.span ℂ (range F)) :=
    ⟨c,fixed,g.1,z,dense,Or.inr core,y,hs.mp s,hm.mp m⟩
  exact ⟨seed a, fun l p => (sectors a unit _ dense (hl.mp l) (hp.mp p)).2⟩

#print axioms CommonTime.words
end CommonTime
