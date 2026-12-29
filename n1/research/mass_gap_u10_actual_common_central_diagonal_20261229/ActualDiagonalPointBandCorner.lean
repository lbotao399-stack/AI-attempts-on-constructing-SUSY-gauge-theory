import XuGap.ActualDiagonalPointTranslationGraph
import XuGap.ActualDiagonalPointSingleBand
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)

omit [CompleteSpace H] in
theorem actualDiagonalBand_cut (j:ℕ) (e:ℝ) (h:(j:ℝ)+1≤e):
    S.cut e*S.resolution.band j=S.resolution.band j:=by
  change S.read (energySymbol e)*S.read (sliceSymbol j)=S.read (sliceSymbol j)
  rw [←S.mul (energySymbol_bounded e) (slice_bounded j)]
  apply S.congr ((energySymbol_bounded e).product (slice_bounded j)) (slice_bounded j)
  intro p hp
  unfold sliceSymbol
  split
  · rename_i hj
    have he:p.1≤e:=hj.2.trans h
    simp [energySymbol,he]
  · simp

theorem actualDiagonalPoint_bandCorner (i:ι) (x:Momentum) (j k:ℕ) (e:ℝ)
    (hj:(j:ℝ)+1≤e) (hk:(k:ℝ)+1≤e):
    S.resolution.band j * physicalPoint (F.form i) e x * S.resolution.band k=
      S.resolution.band j * (F.form i).block x j k * S.resolution.band k:=by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  have hHerm (x y:H):⟪S.resolution.band j x,y⟫_ℂ=⟪x,S.resolution.band j y⟫_ℂ:=by
    have hs:(fun p=>star (sliceSymbol j p))=sliceSymbol j:=by
      funext p
      unfold sliceSymbol
      split <;> simp
    exact (S.starLaw (slice_bounded j) x y).trans (by rw [hs]; rfl)
  rw [←hHerm,←hHerm]
  rw [physicalPoint_element]
  have hju:(S.input e).includeBand (S.resolution.band j u)=
      (⟨S.resolution.band j u,S.resolution.band_smooth j u⟩:S.resolution.smooth):=
    Subtype.ext (congrArg (fun A:H→L[ℂ]H=>A u) (actualDiagonalBand_cut (S:=S) j e hj))
  have hkv:(S.input e).includeBand (S.resolution.band k v)=
      (⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:S.resolution.smooth):=
    Subtype.ext (congrArg (fun A:H→L[ℂ]H=>A v) (actualDiagonalBand_cut (S:=S) k e hk))
  rw [hju,hkv]
  exact actualDiagonalPoint_singleBand S.resolution (F.form i) x j k u v

#print axioms XuGap.actualDiagonalBand_cut
#print axioms XuGap.actualDiagonalPoint_bandCorner
end XuGap
