import XuGap.ActualDiagonalPointBandTranslate
noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)

theorem actualCanonicalPointBlock_pieceMatrix (i:ι) (x:Momentum) (j k:ℕ)
    (u v:S.resolution.smooth):
    ⟪S.resolution.pieces.piece j u,actualCanonicalPointBlock F i x j k
      (S.resolution.pieces.piece k v)⟫_ℂ=
    ⟪S.resolution.pieces.piece j u,(F.form i).block x j k
      (S.resolution.pieces.piece k v)⟫_ℂ:=by
  change ⟪S.resolution.band j u,actualCanonicalPointBlock F i x j k (S.resolution.band k v)⟫_ℂ=_
  unfold actualCanonicalPointBlock
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  have hHerm (a b:H):⟪S.resolution.band j a,b⟫_ℂ=⟪a,S.resolution.band j b⟫_ℂ:=by
    have hs:(fun p=>star (sliceSymbol j p))=sliceSymbol j:=by
      funext p
      unfold sliceSymbol
      split <;> simp
    exact (S.starLaw (slice_bounded j) a b).trans (by rw [hs]; rfl)
  rw [←hHerm,S.resolution.diagonal j j u,S.resolution.diagonal k k v]
  simp only [if_pos rfl]
  rfl

/-- Replace only the unobservable outside-band parts of the formal
original block; the actual point read is exactly unchanged. -/
def actualCanonicalPointForm (i:ι):PointForm S.resolution.pieces where
  read := (F.form i).read
  continuous := (F.form i).continuous
  m := (F.form i).m
  C := (F.form i).C
  nonneg := (F.form i).nonneg
  block := actualCanonicalPointBlock F i
  growth := actualCanonicalPointBlock_norm F i
  resolve x u v := by
    simp_rw [actualCanonicalPointBlock_pieceMatrix F i x _ _ u v]
    exact (F.form i).resolve x u v

theorem actualCanonicalPointForm_read (i:ι):
    (actualCanonicalPointForm F i).read=(F.form i).read:=rfl

#print axioms XuGap.actualCanonicalPointBlock_pieceMatrix
#print axioms XuGap.actualCanonicalPointForm_read
end XuGap
