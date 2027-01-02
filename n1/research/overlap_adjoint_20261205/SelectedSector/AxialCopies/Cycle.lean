import AxialCopies.Isometry
import PatchGap.Plaquette
import PatchGap.Reverse

/-! Each channel retains all four positive-link arguments. Any cyclic traversal or its full reversal has exactly the same chord as the physical square. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
variable {n : ℕ} [NeZero n]

open PatchGap (loop word inverseWord word_group word_append word_reverse)
variable {p : CurlRead n} {w : List (Link n × Bool)}

def traversal (p : CurlRead n) (w : List (Link n × Bool)) :=
  ∃ u v, loop p = u ++ v ∧ (w = v ++ u ∨ w = inverseWord (v ++ u))

theorem traversal.length (h : traversal p w) : w.length = 4 := by
  obtain ⟨u,v,e,h|h⟩ := h <;> subst w <;>
    have k := congrArg List.length e <;>
    simp only [loop,List.length_cons,List.length_nil,List.length_append] at k <;>
    simp only [inverseWord,List.length_map,List.length_reverse,List.length_append] <;> omega

theorem traversal.set (h : traversal p w) :
    PatchGap.possible w = PatchGap.possible (loop p) := by
  obtain ⟨u,v,e,h|h⟩ := h <;> subst w <;> rw [e] <;> ext l <;>
    simp [PatchGap.possible,inverseWord,List.map_map,Function.comp_def,or_comm]

theorem traversal.chord_eq (h : traversal p w) (V : Config n) :
    ∃ g : SU2, word V w = fundamental g ∧ chord g = chord (face V p.1 p.2.1 p.2.2) := by
  obtain ⟨u,v,e,k⟩ := h
  obtain ⟨r,a⟩ := word_group V u
  obtain ⟨s,b⟩ := word_group V v
  have f : face V p.1 p.2.1 p.2.2 = r*s := by
    apply ActualSU2HaarU01.mat_injective
    change fundamental (face V p.1 p.2.1 p.2.2) = fundamental (r*s)
    rw [physical,← PatchGap.word_square V p,e,word_append,a,b,fund_mul]
  rw [f]
  rcases k with rfl|rfl
  · exact ⟨s*r,by rw [word_append,b,a,fund_mul],cyclic _ _⟩
  exact ⟨(s*r)⁻¹,by rw [word_reverse,word_append,b,a,fund_inv,fund_mul],
    by rw [flip_chord,cyclic]⟩

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.traversal
#print axioms XuGap.AxialCopies.traversal.length
#print axioms XuGap.AxialCopies.traversal.set
#print axioms XuGap.AxialCopies.traversal.chord_eq
