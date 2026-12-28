import XuGap.ActualOriginalFieldShift
import XuGap.ActualDiagonalMixedVariation
import XuGap.ActualShiftCoreAlgebra
import XuGap.ActualOriginalLocalityPlateau

noncomputable section
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (hp : ∀ n,0<e n)
variable (F F' : ℕ → Module.End ℂ S.resolution.smooth)
  (hF : OriginalRowModel S e hp F) (hF' : OriginalRowModel S e hp F')

omit [CompleteSpace H] in
theorem actualNativeRow_shift (y : Momentum)
    (h : ∀ i (x : S.resolution.smooth),
      (F' i ⟨S.U ((e i)⁻¹ • splitPosition y) x,S.U_smooth _ x.property⟩:H) =
        S.U ((e i)⁻¹ • splitPosition y) (F i x:H)) :
    let T := actualJointSpectrum U S e (fun n=>(hp n).le) hp
    (actualRowRapid U S e hp F' hF').linear T.resolution =
      T.shiftCore y ((actualRowRapid U S e hp F hF).linear T.resolution) := by
  let T := actualJointSpectrum U S e (fun n=>(hp n).le) hp
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have hv : nativeTranslatedCore U S e (fun n=>(hp n).le) hp
      (splitPosition y) (T.translate (-y) v) = v := by
    apply Subtype.ext
    change T.move y (T.move (-y) (v:Hilbert U S e (fun n=>(hp n).le))) = v
    rw [← ContinuousLinearMap.mul_apply,← T.move_add,add_neg_cancel,T.move_zero,
      ContinuousLinearMap.one_apply]
  have hh := actualOriginalField_shift U S e (fun n=>(hp n).le) hp
    (splitPosition y) F F' h hF.bounds.1 hF.bounds.2 hF'.bounds.1 hF'.bounds.2
    hF.degree hF'.degree hF.rows hF'.rows (T.translate (-y) v)
  rw [hv] at hh
  exact hh

variable (G GA FA : ℕ → Module.End ℂ S.resolution.smooth)
  (hG : OriginalRowModel S e hp G) (hGA : OriginalRowModel S e hp GA)
  (hFA : OriginalRowModel S e hp FA)

include hGA hFA in
theorem actualNativeRow_locality
    (fF : ∀ i (u v:S.resolution.smooth),⟪(F i u:H),(v:H)⟫_ℂ=⟪(u:H),(FA i v:H)⟫_ℂ)
    (fG : ∀ i (u v:S.resolution.smooth),⟪(G i u:H),(v:H)⟫_ℂ=⟪(u:H),(GA i v:H)⟫_ℂ)
    (z : ℂ) (h : ∀ i, F i * G i = z • (G i * F i)) :
    let T := actualJointSpectrum U S e (fun n=>(hp n).le) hp
    (actualRowRapid U S e hp F hF).linear T.resolution *
      (actualRowRapid U S e hp G hG).linear T.resolution =
      z • ((actualRowRapid U S e hp G hG).linear T.resolution *
        (actualRowRapid U S e hp F hF).linear T.resolution) :=
  originalNativeLocality_limit S e (fun n=>(hp n).le) hp F FA G GA fF fG
    hF.bounds hG.bounds hFA.bounds hGA.bounds U hF.degree hG.degree hF.rows hG.rows z h

#print axioms XuGap.ActualUltraPreHilbert.actualNativeRow_shift
#print axioms XuGap.ActualUltraPreHilbert.actualNativeRow_locality
end ActualUltraPreHilbert
end XuGap
