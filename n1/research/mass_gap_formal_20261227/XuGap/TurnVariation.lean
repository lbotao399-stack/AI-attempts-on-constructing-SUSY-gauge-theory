import XuGap.BandTurn

/-!
# Adding the weight of one physical charge to an even field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {e : GapScale} {b c d : ℝ}
  {u v : H} {D Y : ℝ → H →L[ℂ] H}
variable {L : Type} [Group L] [TopologicalSpace L] {A : LorentzAction S L} {g : L} {z : ℂ}
variable {Q R Q' R' : ℝ → H →L[ℂ] H} {w : ℂ}

variable (h : SliceTurn A g e z D Y) (q : BandTurn A g w Q Q')

include h q in
theorem SliceTurn.right_charge :
    SliceTurn A g e (z*w) (fun b => D b * Q (b*e)) (fun c => Y c * Q' (c*e)) := by
  intro b c u v hb hc hu hv wu wv
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,q.charge hb hc hv wv,
    map_smul,inner_smul_right,h hb hc hu (q.source.input hb v) wu (q.fixed hb hc hv wv)]
  ring

variable [CompleteSpace H]

include h in
theorem SliceTurn.left_charge
    (a : BandTurn A g w (fun d => ContinuousLinearMap.adjoint (Q d))
      (fun d => ContinuousLinearMap.adjoint (Q' d))) (hw : conj w = w) :
    SliceTurn A g e (z*w) (fun b => Q (b*e) * D b) (fun c => Q' (c*e) * Y c) := by
  intro b c u v hb hc hu hv wu wv
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_left (Q _),
    a.charge hb hc hu wu,inner_smul_left,hw,
    h hb hc (a.source.input hb u) hv (a.fixed hb hc hu wu) wv]
  ring

include h q in
theorem SliceTurn.variation
    (a : BandTurn A g w (fun d => ContinuousLinearMap.adjoint (Q d))
      (fun d => ContinuousLinearMap.adjoint (Q' d))) (hw : conj w = w) :
    SliceTurn A g e (z*w) (variationSlice (fun b => Q (b*e)) D)
      (variationSlice (fun c => Q' (c*e)) Y) :=
  SliceTurn.scale (SliceTurn.sub (h.left_charge a hw) (h.right_charge q)) descentPhase

#print axioms XuGap.SliceTurn.right_charge
#print axioms XuGap.SliceTurn.left_charge
#print axioms XuGap.SliceTurn.variation

end XuGap
