import XuGap.ActualTranslateSeminorm
import XuGap.PhysicalBand
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H)
theorem actualBand_cut_succ (j:ℕ):
    S.cut ((j:ℝ)+1)*S.resolution.band j=S.resolution.band j:=by
  change S.read (energySymbol ((j:ℝ)+1)) * S.read (sliceSymbol j)=S.read (sliceSymbol j)
  rw [←S.mul (energySymbol_bounded _) (slice_bounded _)]
  congr 1
  funext p
  by_cases hp:p.1≤(j:ℝ)+1 <;> simp [energySymbol,sliceSymbol,hp]
theorem actualTranslate_piece_lipschitz (x y:Momentum) (j:ℕ) (v:S.resolution.smooth):
    ‖S.resolution.pieces.piece j (S.translate x v-S.translate y v)‖≤
      4*((j:ℝ)+1)*‖x-y‖*‖S.resolution.pieces.piece j v‖:=by
  rw [map_sub]
  change ‖S.read (sliceSymbol j) (S.move x v)-S.read (sliceSymbol j) (S.move y v)‖≤_
  have hmove (z:Momentum):S.read (sliceSymbol j) (S.move z v)=S.move z (S.read (sliceSymbol j) v):=
    congrArg (fun A:H→L[ℂ]H=>A v) (actualSpectralRead_commMove S (slice_bounded j) z).eq
  rw [hmove x,hmove y]
  have hfix:S.cut ((j:ℝ)+1) (S.read (sliceSymbol j) v)=S.read (sliceSymbol j) v:=by
    simpa only [ContinuousLinearMap.mul_apply] using congrArg (fun A:H→L[ℂ]H=>A v)
      (actualBand_cut_succ S j)
  have hm (z:Momentum):S.bandWave ((j:ℝ)+1) z (S.read (sliceSymbol j) v)=
      S.move z (S.read (sliceSymbol j) v):=by
    rw [JointSpectrum.bandWave,ContinuousLinearMap.mul_apply,hfix]
  rw [←hm x,←hm y,←ContinuousLinearMap.sub_apply]
  exact ((S.bandWave _ x-S.bandWave _ y).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (S.bandWave_change (by positivity) x y) (norm_nonneg _))
theorem actualTranslate_p_lipschitz (x y:Momentum) (m:ℕ) (v:S.resolution.smooth):
    S.resolution.pieces.p m (S.translate x v-S.translate y v)≤
      4*‖x-y‖*S.resolution.pieces.p (m+1) v:=by
  apply S.resolution.pieces.least
  intro j
  calc
    _≤(1+(j:ℝ))^m*(4*((j:ℝ)+1)*‖x-y‖*‖S.resolution.pieces.piece j v‖):=
      mul_le_mul_of_nonneg_left (actualTranslate_piece_lipschitz S x y j v) (by positivity)
    _=4*‖x-y‖*((1+(j:ℝ))^(m+1)*‖S.resolution.pieces.piece j v‖):=by rw [pow_succ];ring
    _≤_:=mul_le_mul_of_nonneg_left (S.resolution.pieces.dom (m+1) j v) (by positivity)
#print axioms XuGap.actualBand_cut_succ
#print axioms XuGap.actualTranslate_piece_lipschitz
#print axioms XuGap.actualTranslate_p_lipschitz
end XuGap
