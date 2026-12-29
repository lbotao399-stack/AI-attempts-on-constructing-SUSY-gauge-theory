import XuGap.ActualDiagonalPointBandCentral
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)

def actualCanonicalPointBlock (i:ι) (x:Momentum) (j k:ℕ):H→L[ℂ]H:=
  S.resolution.band j * (F.form i).block x j k * S.resolution.band k

theorem actualCanonicalPointBlock_norm (i:ι) (x:Momentum) (j k:ℕ):
    ‖actualCanonicalPointBlock F i x j k‖ ≤ (F.form i).C*(1+(j:ℝ)+k)^(F.form i).m:=by
  unfold actualCanonicalPointBlock
  calc
    _≤ ‖S.resolution.band j * (F.form i).block x j k‖ * ‖S.resolution.band k‖:=norm_mul_le _ _
    _≤ (‖S.resolution.band j‖*‖(F.form i).block x j k‖)*‖S.resolution.band k‖:=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _≤ ‖(F.form i).block x j k‖:=by
      have h1:‖S.resolution.band j‖ ≤ 1:=S.resolution.contract j
      have h2:‖S.resolution.band k‖ ≤ 1:=S.resolution.contract k
      exact (mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) h1) h2 (norm_nonneg _)
        (norm_nonneg _)).trans_eq (mul_one _)
    _≤_ := (F.form i).growth x j k

theorem actualCanonicalPointBlock_read (i:ι) (x:Momentum) (j k:ℕ) (u v:H):
    ⟪u,actualCanonicalPointBlock F i x j k v⟫_ℂ =
      (F.form i).read x ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
        ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:=by
  let e:ℝ:=max ((j:ℝ)+1) ((k:ℝ)+1)
  rw [actualCanonicalPointBlock,←actualDiagonalPoint_bandCorner F i x j k e
    (le_max_left _ _) (le_max_right _ _)]
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  have hHerm (x y:H):⟪S.resolution.band j x,y⟫_ℂ=⟪x,S.resolution.band j y⟫_ℂ:=by
    have hs:(fun p=>star (sliceSymbol j p))=sliceSymbol j:=by
      funext p
      unfold sliceSymbol
      split <;> simp
    exact (S.starLaw (slice_bounded j) x y).trans (by rw [hs]; rfl)
  rw [←hHerm,physicalPoint_element]
  have hju:(S.input e).includeBand (S.resolution.band j u)=
      (⟨S.resolution.band j u,S.resolution.band_smooth j u⟩:S.resolution.smooth):=
    Subtype.ext (congrArg (fun A:H→L[ℂ]H=>A u) (actualDiagonalBand_cut (S:=S) j e (le_max_left _ _)))
  have hkv:(S.input e).includeBand (S.resolution.band k v)=
      (⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:S.resolution.smooth):=
    Subtype.ext (congrArg (fun A:H→L[ℂ]H=>A v) (actualDiagonalBand_cut (S:=S) k e (le_max_right _ _)))
  rw [hju,hkv]

theorem actualCanonicalPointBlock_weakContinuous (i:ι) (j k:ℕ) (u v:H):
    Continuous (fun x:Momentum=>⟪u,actualCanonicalPointBlock F i x j k v⟫_ℂ):=by
  simp_rw [actualCanonicalPointBlock_read]
  exact (F.form i).continuous _ _

#print axioms XuGap.actualCanonicalPointBlock_norm
#print axioms XuGap.actualCanonicalPointBlock_read
#print axioms XuGap.actualCanonicalPointBlock_weakContinuous
end XuGap
