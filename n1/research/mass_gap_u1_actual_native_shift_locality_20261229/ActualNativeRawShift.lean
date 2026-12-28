import XuGap.ActualOriginalShiftRows
import XuGap.ActualNativeRowShiftLocality
import XuGap.ActualOriginalLocalPair

noncomputable section
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (hp : ∀ n,0<e n)
variable (F : ℕ → Module.End ℂ S.resolution.smooth)

omit [CompleteSpace H] in
theorem actualNativeRow_model_irrel (h h' : OriginalRowModel S e hp F) :
    (actualRowRapid U S e hp F h).linear _ =
      (actualRowRapid U S e hp F h').linear _ := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rfl

theorem actualSplitPosition_smul (a : ℝ) (x : Momentum) :
    splitPosition (a • x) = a • splitPosition x := rfl

omit [CompleteSpace H] in
theorem actualShiftRows_scaled_cov (x : Momentum) (n : ℕ) (v : S.resolution.smooth) :
    (actualShiftRows S F (fun i=>(e i)⁻¹ • x) n
       ⟨S.U ((e n)⁻¹ • splitPosition x) v,S.U_smooth _ v.property⟩:H) =
        S.U ((e n)⁻¹ • splitPosition x) (F n v:H) := by
  rw [← actualSplitPosition_smul]
  let y:=(e n)⁻¹ • x
  change (S.shiftCore y (F n) (S.translate y v):H)=S.move y (F n v:H)
  change (S.move y (F n (S.translate (-y) (S.translate y v)):H))=_
  rw [actualTranslate_cancel S]

omit [CompleteSpace H] in
theorem actualNativeRawShift (d : ℕ) (hRaw : ActualRawEq13 S e F d) (x : Momentum) :
    let T := actualJointSpectrum U S e (fun n=>(hp n).le) hp
    let G := actualShiftRows S F (fun i=>(e i)⁻¹ • x)
    let hG := actualOriginalRowModel_fromRawEq13 S e hp G d (actualRawEq13_shiftRows S e hp F d hRaw _)
    (actualRowRapid U S e hp G hG).linear T.resolution =
      T.shiftCore x ((actualRowRapid U S e hp F (actualOriginalRowModel_fromRawEq13 S e hp F d hRaw)).linear T.resolution) :=
  actualNativeRow_shift U S e hp F _ _ _ x (actualShiftRows_scaled_cov S e F x)

variable (L : OriginalLocalPair S e (fun n=>(hp n).le))
def OriginalLocalPair.rowF : OriginalRowModel S e hp L.F := ⟨⟨L.hF,L.hFt⟩,L.p,L.hB⟩
def OriginalLocalPair.rowG : OriginalRowModel S e hp L.G := ⟨⟨L.hG,L.hGt⟩,L.q,L.hD⟩
omit [CompleteSpace H] in
theorem OriginalLocalPair.act_eqRow (h : OriginalRowModel S e hp L.F) :
    L.act U S e (fun n=>(hp n).le) hp = (actualRowRapid U S e hp L.F h).linear _ :=
  actualNativeRow_model_irrel U S e hp L.F (L.rowF S e hp) h
omit [CompleteSpace H] in
theorem OriginalLocalPair.back_eqRow (h : OriginalRowModel S e hp L.G) :
    L.back U S e (fun n=>(hp n).le) hp = (actualRowRapid U S e hp L.G h).linear _ :=
  actualNativeRow_model_irrel U S e hp L.G (L.rowG S e hp) h

#print axioms XuGap.ActualUltraPreHilbert.actualNativeRow_model_irrel
#print axioms XuGap.ActualUltraPreHilbert.actualSplitPosition_smul
#print axioms XuGap.ActualUltraPreHilbert.actualShiftRows_scaled_cov
#print axioms XuGap.ActualUltraPreHilbert.actualNativeRawShift
#print axioms XuGap.ActualUltraPreHilbert.OriginalLocalPair.act_eqRow
#print axioms XuGap.ActualUltraPreHilbert.OriginalLocalPair.back_eqRow
end ActualUltraPreHilbert
end XuGap
