import XuGap.SliceTurn

/-!
# Tensor weight for linear combinations of finite-band fields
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

include h in
theorem SliceTurn.add (k : SliceTurn A g e z D' Y') :
    SliceTurn A g e z (D+D') (Y+Y') := by
  intro b c u v hb hc hu hv wu wv
  simp only [Pi.add_apply,ContinuousLinearMap.add_apply,inner_add_right,mul_add]
  rw [h hb hc hu hv wu wv,k hb hc hu hv wu wv]

include h in
theorem SliceTurn.scale (w : ℂ) :
    SliceTurn A g e z (w • D) (w • Y) := by
  intro b c u v hb hc hu hv wu wv
  simp only [Pi.smul_apply,ContinuousLinearMap.smul_apply,inner_smul_right]
  rw [h hb hc hu hv wu wv,mul_left_comm]

include h in
theorem SliceTurn.sub (k : SliceTurn A g e z D' Y') :
    SliceTurn A g e z (D-D') (Y-Y') := by
  intro b c u v hb hc hu hv wu wv
  simp only [Pi.sub_apply,ContinuousLinearMap.sub_apply,inner_sub_right,mul_sub]
  rw [h hb hc hu hv wu wv,k hb hc hu hv wu wv]

include h in
theorem SliceTurn.congr (a : ∀ b, 0 < b → D b = D' b) (k : ∀ b, 0 < b → Y b = Y' b) :
    SliceTurn A g e z D' Y' := by
  intro b c u v hb hc hu hv wu wv
  rw [← a _ hb,← k _ hc,h hb hc hu hv wu wv]

theorem SliceTurn.zero (A : LorentzAction S L) (g : L) (e : GapScale) (z : ℂ) :
    SliceTurn A g e z 0 0 := by
  intro b c u v _ _ _ _ _ _
  simp

#print axioms XuGap.SliceTurn.add
#print axioms XuGap.SliceTurn.scale
#print axioms XuGap.SliceTurn.sub
#print axioms XuGap.SliceTurn.congr
#print axioms XuGap.SliceTurn.zero

end XuGap
