import XuGap.ReverseLeg

/-!
# The physical polynomial and the transported matrix entries agree
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {e : GapScale} {b c d : ℝ}
  {u v : H} {D Y : ℝ → H →L[ℂ] H}
variable {L : Type} [Group L] [TopologicalSpace L] {A : LorentzAction S L} {g : L} {z : ℂ}
variable [CompleteSpace H] {U V : CoreField S.resolution.smooth} {K C : ℝ}
     {m : ℕ} (hk : 0 ≤ K) (h : EnergyLipschitz (A.momentum g⁻¹) K) (hb : K*c ≤ b)

omit [CompleteSpace H] in
include hk h hb in
theorem LorentzAction.reverse_input (e : GapScale) (u : H) :
    (S.input (b*e)).includeBand (A.reverseLeg g e c u) =
      (A.symmetry g).V.symm ((S.input (c*e)).includeBand u) :=
  Subtype.ext (A.reverse_fixed g e hk h hb u)

include hk h hb in
theorem LorentzAction.forward_corner (e : GapScale)
    (U : CoreField S.resolution.smooth) :
    A.forwardBlock g e c (U.corner e b) = ((A.symmetry g).map U).corner e c := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [A.block_inner,U.corner_value,CoreField.corner_value,
    A.reverse_input hk h hb,A.reverse_input hk h hb]
  let T := A.symmetry g
  let a := (S.input (c*e)).includeBand u
  let t := (S.input (c*e)).includeBand v
  change ⟪(T.V.symm a : H),(U.act (T.V.symm t) : H)⟫_ℂ =
    ⟪(a:H),(T.V.conj U.act t : H)⟫_ℂ
  rw [LinearEquiv.conj_apply_apply,T.agree,← T.U.inner_map_map (T.V.symm a : H),
    ← T.agree (T.V.symm a),LinearEquiv.apply_symm_apply]

#print axioms XuGap.LorentzAction.reverse_input
#print axioms XuGap.LorentzAction.forward_corner

end XuGap
