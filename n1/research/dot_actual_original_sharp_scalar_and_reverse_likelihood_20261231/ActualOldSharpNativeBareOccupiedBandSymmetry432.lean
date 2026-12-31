import ActualOldSharpNativeCenteredRowSymmetry432
import XuGap.ActualU1WilsonFrameU01

/-! Literal original bare Wilson occupied sign projection
(P=(1+sign H)/2) under actual native all-AP symmetry.
Improper chirality reversal changes H sign and exchanges
the two physical bands, not a new reference state or
off-admitted projection assertion. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 SeaTranslations ActualU1WilsonFrameU01
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldReflectSpinGrading432(v:Normal):
    reflectSpin v*gradingSpin= -gradingSpin*reflectSpin v:=by
  unfold reflectSpin
  rw [smul_mul_assoc,Matrix.mul_assoc,←neg_eq_iff_eq_neg.mpr v.odd,
    Matrix.mul_neg,←Matrix.mul_assoc,grading_sq,Matrix.one_mul,Matrix.mul_smul_comm,
    ←Matrix.mul_assoc,Matrix.neg_mul,grading_sq,Matrix.one_mul]
  simp [smul_neg]

theorem actualOldSpinChirFlip432(v:Normal):
    (spin (n:=n) v).actOp chir= -chir:=by
  rw [←liftSpin_neg]
  apply lifted_action
  exact actualOldReflectSpinGrading432 v

theorem actualOldReflectionChirFlip432(μ:Fin 4):
    (reflection (n:=n) μ).basis.actOp chir= -chir:=by
  change (mirror μ).actOp (liftSpin gradingSpin)=_
  rw [mirror_spin]
  exact actualOldSpinChirFlip432 (clifford μ)

theorem actualOldExchangeChirFlip432{i j:Fin 4}(h:i≠j):
    (exchangeAxes (n:=n) h).basis.actOp chir= -chir:=by
  change (interchange h).actOp (liftSpin gradingSpin)=_
  rw [interchange,composition,BasisMove.act_eq _ (sites_spin _ _)]
  exact actualOldSpinChirFlip432 (bisector h)

theorem actualOldPolarityOdd432(H:Op n):polarity (-H)= -polarity H:=by
  unfold polarity slack
  simp [neg_pow,neg_smul,neg_mul,pow_two]

theorem actualOldPolarityAct432(b:BasisMove n)(H:Op n):
    b.actOp (polarity H)=polarity (b.actOp H):=by
  simp [polarity,slack,map_mul,map_smul,b.act_tsum,b.act_power,map_sub,b.act_one]

def actualOldBareOccupiedProjection432(U:Config n):Op n:=
  (1/2:ℂ) • (1+polarity (wilsonH U))

theorem actualOldBareOccupiedBandExchange432(g:Symmetry n)(U:Config n)
    (hCh:g.basis.actOp chir= -chir):
    g.basis.actOp (actualOldBareOccupiedProjection432 U)=
      1-actualOldBareOccupiedProjection432 (g.move U):=by
  have hH:g.basis.actOp (wilsonH U)= -wilsonH (g.move U):=by
    unfold wilsonH
    rw [map_mul,hCh,g.wilson,neg_mul]
  unfold actualOldBareOccupiedProjection432
  rw [map_smul,map_add,g.basis.act_one,actualOldPolarityAct432,hH,actualOldPolarityOdd432]
  module

theorem actualOldBareOccupiedReflection432(U:Config n)(μ:Fin 4):
    (reflection μ).basis.actOp (actualOldBareOccupiedProjection432 U)=
      1-actualOldBareOccupiedProjection432 (mirrored μ U):=
  actualOldBareOccupiedBandExchange432 (reflection μ) U (actualOldReflectionChirFlip432 μ)

theorem actualOldBareOccupiedExchangeAxes432(U:Config n){i j:Fin 4}(h:i≠j):
    (exchangeAxes h).basis.actOp (actualOldBareOccupiedProjection432 U)=
      1-actualOldBareOccupiedProjection432 (renameLinks (Equiv.swap i j) U):=
  actualOldBareOccupiedBandExchange432 (exchangeAxes h) U (actualOldExchangeChirFlip432 h)

theorem actualOldBareOccupiedTranslation432(U:Config n)(ν:Fin 4):
    (translation ν).basis.actOp (actualOldBareOccupiedProjection432 U)=
      actualOldBareOccupiedProjection432 (step ν U):=by
  have hH:(translation ν).basis.actOp (wilsonH U)=wilsonH (step ν U):=by
    unfold wilsonH
    rw [map_mul]
    change (axesStep ν).actOp (liftSpin gradingSpin)*(translation ν).basis.actOp (wilsonX U)=_
    rw [axesStep_spin,(translation ν).wilson]
  unfold actualOldBareOccupiedProjection432
  rw [map_smul,map_add,BasisMove.act_one,actualOldPolarityAct432,hH]

end
end XuGap
