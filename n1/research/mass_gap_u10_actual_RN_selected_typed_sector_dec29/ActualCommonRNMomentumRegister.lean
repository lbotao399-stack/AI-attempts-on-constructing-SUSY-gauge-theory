import XuGap.ActualCommonRNChargeRoster
import XuGap.FourGenerators
noncomputable section
open Filter Topology Set
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S:JointSpectrum H) (j:Fin 4)

/-- Literal original lower coordinate momentum on the same true unit
band of the actual joint spectrum; no independent generator chosen. -/
def actualRNMomentumCol (k:ℕ):H→L[ℂ]H:=S.read (momentumSymbol j ((k:ℝ)+1))*S.resolution.band k

omit [CompleteSpace H] in
theorem actualRNMomentumCol_bound (k:ℕ):‖actualRNMomentumCol S j k‖≤1*(1+(k:ℝ))^1:=by
  have hm:‖S.read (momentumSymbol j ((k:ℝ)+1))‖≤(k:ℝ)+1:=by
    apply S.cost (momentum_bounded _ _)
    intro p
    unfold momentumSymbol
    split
    · rw [Complex.norm_real]
      next hp=>exact (component_future j p hp.1).trans hp.2
    · simp; positivity
  unfold actualRNMomentumCol
  exact (norm_mul_le _ _).trans ((mul_le_mul hm (S.resolution.contract k) (norm_nonneg _) (by positivity)).trans_eq (by ring))

omit [CompleteSpace H] in
theorem actualRNMomentumCol_diagonal (k l:ℕ):S.resolution.band l*actualRNMomentumCol S j k=
    if k=l then actualRNMomentumCol S j k else 0:=by
  have hc:Commute (S.resolution.band l) (S.read (momentumSymbol j ((k:ℝ)+1))):=by
    change Commute (S.read (sliceSymbol l)) (S.read (momentumSymbol j ((k:ℝ)+1)))
    unfold Commute SemiconjBy
    rw [←S.mul (slice_bounded _) (momentum_bounded _ _),←S.mul (momentum_bounded _ _) (slice_bounded _)]
    exact congrArg S.read (funext fun _=>mul_comm _ _)
  unfold actualRNMomentumCol
  rw [←mul_assoc,hc.eq,mul_assoc]
  change S.read (momentumSymbol j ((k:ℝ)+1))*(S.read (sliceSymbol l)*S.read (sliceSymbol k))=_
  rw [S.slice_mul]
  by_cases he:k=l
  · subst l; simp; rfl
  · simp [he,Ne.symm he]

def actualRNMomentumRegister : ActualRNDiagonalRegister S.resolution where
  col:=actualRNMomentumCol S j
  m:=1
  K:=1
  nonneg:=by norm_num
  bound:=actualRNMomentumCol_bound S j
  diagonal:=actualRNMomentumCol_diagonal S j

/-- The finite-cut identity is the generator predicate itself; it is
proved for all real cuts using the same actual spectral symbols. -/
theorem actualRNMomentumRegister_generator:IsTranslationGenerator S j (actualRNMomentumRegister S j).act:=by
  intro e he v
  have hc (k:ℕ):Commute (S.resolution.band k) (S.cut e):=
    S.cut_comm (slice_bounded _) e
  have hEq (k:ℕ):S.resolution.band k (S.cut e ((actualRNMomentumRegister S j).act v))=
      S.resolution.band k (S.read (momentumSymbol j e) v):=by
    rw [←ContinuousLinearMap.mul_apply,(hc k).eq,ContinuousLinearMap.mul_apply,ActualRNDiagonalRegister.band]
    change S.cut e (actualRNMomentumCol S j k (S.resolution.band k v))=_
    unfold actualRNMomentumCol
    rw [ContinuousLinearMap.mul_apply,S.resolution.diagonal]
    simp only [if_true]
    change S.read (energySymbol e) (S.read (momentumSymbol j ((k:ℝ)+1)) (S.read (sliceSymbol k) v)) =
      S.read (sliceSymbol k) (S.read (momentumSymbol j e) v)
    simp only [←ContinuousLinearMap.mul_apply]
    rw [←mul_assoc,←S.mul (energySymbol_bounded _) (momentum_bounded _ _),
      ←S.mul ((energySymbol_bounded _).product (momentum_bounded _ _)) (slice_bounded _),
      ←S.mul (slice_bounded _) (momentum_bounded _ _)]
    apply congrArg (fun A:H→L[ℂ]H=>A v)
    apply S.congr (((energySymbol_bounded _).product (momentum_bounded _ _)).product (slice_bounded _))
      ((slice_bounded _).product (momentum_bounded _ _))
    intro p hp
    by_cases hband:(k=0∨(k:ℝ)<p.1)∧p.1≤(k:ℝ)+1
    · by_cases hcut:p.1≤e <;> simp [sliceSymbol,hband,energySymbol,momentumSymbol,hp,hband.2,hcut]
    · simp [sliceSymbol,hband]
  exact tendsto_nhds_unique (S.resolution.exhaustive _) ((S.resolution.exhaustive _).congr' (Eventually.of_forall fun n=>by simp_rw [hEq]))

#print axioms XuGap.actualRNMomentumCol_bound
#print axioms XuGap.actualRNMomentumCol_diagonal
#print axioms XuGap.actualRNMomentumRegister_generator
end XuGap
