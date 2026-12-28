import XuGap.TurnAlgebra
import XuGap.PlacedCore

/-!
# The same boost at the two spatially translated sites
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {e : GapScale} {b c d : ℝ}
  {u v : H} {D Y : ℝ → H →L[ℂ] H}
variable {L : Type} [Group L] [TopologicalSpace L] {A : LorentzAction S L} {g : L} {z : ℂ}
variable {D' Y' : ℝ → H →L[ℂ] H}
    (h : SliceTurn A g e z D Y)

theorem FiniteLeg.move (h : FiniteLeg S e b u) (x : Momentum) :
    FiniteLeg S e b (S.move x u) := by
  unfold FiniteLeg at *
  change S.cut _ (S.U _ u) = S.U _ u
  rw [← ContinuousLinearMap.mul_apply,(S.U_cut _ _).symm.eq,ContinuousLinearMap.mul_apply,h]

theorem LorentzAction.move (A : LorentzAction S L) (g : L) (x : Momentum) (u : H) :
    S.move (A.position g x) ((A.motion g).W u) = (A.motion g).W (S.move x u) :=
  A.covariant g x u

include h in
theorem SliceTurn.shift (x : Momentum) :
    SliceTurn A g e z (fun b => S.transport x (D b))
      (fun c => S.transport (A.position g x) (Y c)) := by
  intro b c u v hb hc hu hv wu wv
  rw [S.transport_inner,S.transport_inner,← map_neg,A.move,A.move]
  apply h hb hc (hu.move _) (hv.move _)
  · rw [← A.move]
    exact wu.move _
  rw [← A.move]
  exact wv.move _

include h in
theorem SliceTurn.atSite {x y : Spatial} (s : A.position g (spaceVector x) = spaceVector y) :
    SliceTurn A g e z (S.atSite e x D) (S.atSite e y Y) := by
  intro b c u v hb hc hu hv wu wv
  have hp := h.shift ((e:ℝ)⁻¹ • spaceVector x) hb hc hu hv wu wv
  rw [map_smul,s] at hp
  exact hp

#print axioms XuGap.FiniteLeg.move
#print axioms XuGap.LorentzAction.move
#print axioms XuGap.SliceTurn.shift
#print axioms XuGap.SliceTurn.atSite

end XuGap
