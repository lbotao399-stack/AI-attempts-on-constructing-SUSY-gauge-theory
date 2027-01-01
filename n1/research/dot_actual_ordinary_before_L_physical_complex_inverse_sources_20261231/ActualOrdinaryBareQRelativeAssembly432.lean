import ActualOrdinaryBareQNormalizedInverse432

/-! Actual normalized Q form relative assembly from the literal
direct block, one centered noise row and actual L0 completion.
The premises are precisely the three physical row norm receipts,
not an arbitrary assumed perturbation of a numerical final Q.
All products use the same real endpoint M inverse half-weight. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def ActualPhysicalActionSquareBound432 {I J:Type}[Fintype I][Fintype J]
    (A:Matrix I J ℂ)(C:ℝ):Prop:=
  ∀v:J→ℂ,actualAliasEuclideanNormSq432 (A*ᵥ v)≤C*actualAliasEuclideanNormSq432 v

theorem actualPhysicalActionBoundMul432 {I J K:Type}[Fintype I][Fintype J][Fintype K]
    (A:Matrix I J ℂ)(B:Matrix J K ℂ)(C D:ℝ)(hC:0≤C)
    (hA:ActualPhysicalActionSquareBound432 A C)(hB:ActualPhysicalActionSquareBound432 B D):
    ActualPhysicalActionSquareBound432 (A*B) (C*D):=by
  intro v
  rw [←Matrix.mulVec_mulVec]
  exact (hA (B*ᵥ v)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hB v) hC)

theorem actualPhysicalActionBoundAdd432 {I J:Type}[Fintype I][Fintype J]
    (A B:Matrix I J ℂ)(C D:ℝ)
    (hA:ActualPhysicalActionSquareBound432 A C)(hB:ActualPhysicalActionSquareBound432 B D):
    ActualPhysicalActionSquareBound432 (A+B) (2*(C+D)):=by
  intro v
  rw [Matrix.add_mulVec]
  exact (actualAliasNormSqAdd432 (A*ᵥv) (B*ᵥv)).trans (by
    nlinarith [hA v,hB v])

theorem actualPhysicalActionBoundScale432 {I J:Type}[Fintype I][Fintype J]
    (A:Matrix I J ℂ)(z:ℂ)(C:ℝ)
    (hA:ActualPhysicalActionSquareBound432 A C):
    ActualPhysicalActionSquareBound432 (z • A) (‖z‖^2*C):=by
  intro v
  rw [Matrix.smul_mulVec]
  unfold actualAliasEuclideanNormSq432
  simp_rw [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hA v) (sq_nonneg ‖z‖)).trans_eq (by ring)

theorem actualPhysicalActionBoundMulDifference432 {I J K:Type}[Fintype I][Fintype J][Fintype K]
    (A A0:Matrix I J ℂ)(B B0:Matrix J K ℂ)(C δ:ℝ)(hC:0≤C)
    (hA:ActualPhysicalActionSquareBound432 A C)
    (hB0:ActualPhysicalActionSquareBound432 B0 C)
    (hΔA:ActualPhysicalActionSquareBound432 (A-A0) (C*δ^2))
    (hΔB:ActualPhysicalActionSquareBound432 (B-B0) (C*δ^2)):
    ActualPhysicalActionSquareBound432 (A*B-A0*B0) (4*C^2*δ^2):=by
  rw [show A*B-A0*B0=(A-A0)*B0+A*(B-B0) by noncomm_ring]
  have h1:=actualPhysicalActionBoundMul432 (A-A0) B0 (C*δ^2) C (by positivity) hΔA hB0
  have h2:=actualPhysicalActionBoundMul432 A (B-B0) C (C*δ^2) hC hA hΔB
  convert actualPhysicalActionBoundAdd432 _ _ _ _ h1 h2 using 1 <;> ring

def actualOrdinaryBareFineNormalizedBlock432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(p pR:HistMomentum):
    Matrix (ActualOrdinaryAliasJointIndex432 step) (ActualOrdinaryAliasJointIndex432 step) ℂ:=
  actualOrdinaryAliasMinvRoot432 step pR*
    ((step.L:ℂ)^4 • actualOrdinaryBareAliasCurvatureBlock432 steps step p)*
      actualOrdinaryAliasMinvRoot432 step pR

def actualOrdinaryNoiseNormalizedRight432 (step:ActualOrdinaryHistoryStep)(p pR:HistMomentum):
    Matrix (Fin 4) (ActualOrdinaryAliasJointIndex432 step) ℂ:=
  actualOrdinaryAliasNoiseMatrix432 step p*actualOrdinaryAliasMinvRoot432 step pR

def actualOrdinaryNoiseNormalizedLeft432 (step:ActualOrdinaryHistoryStep)(p pR:HistMomentum):
    Matrix (ActualOrdinaryAliasJointIndex432 step) (Fin 4) ℂ:=
  actualOrdinaryAliasMinvRoot432 step pR*actualOrdinaryAliasNoiseSharp432 step p

def actualOrdinaryL0NormalizedRight432 (step:ActualOrdinaryHistoryStep)(p pR:HistMomentum):
    Matrix (HistAlias step.L) (ActualOrdinaryAliasJointIndex432 step) ℂ:=
  (step.L:ℂ)^2 • (actualOrdinaryAliasL0Matrix432 step p*actualOrdinaryAliasMinvRoot432 step pR)

def actualOrdinaryL0NormalizedLeft432 (step:ActualOrdinaryHistoryStep)(p pR:HistMomentum):
    Matrix (ActualOrdinaryAliasJointIndex432 step) (HistAlias step.L) ℂ:=
  (step.L:ℂ)^2 • (actualOrdinaryAliasMinvRoot432 step pR*actualOrdinaryAliasL0Sharp432 step p)

theorem actualOrdinaryBareQNormalizedSplit432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(p pR:HistMomentum):
    actualOrdinaryBareQNormalized432 steps step p pR=
      actualOrdinaryBareFineNormalizedBlock432 steps step p pR+
      (step.κ:ℂ) • (actualOrdinaryNoiseNormalizedLeft432 step p pR*
        actualOrdinaryNoiseNormalizedRight432 step p pR)+
      actualOrdinaryL0NormalizedLeft432 step p pR*actualOrdinaryL0NormalizedRight432 step p pR:=by
  unfold actualOrdinaryBareQNormalized432 actualOrdinaryBareQForm432
    actualOrdinaryBareFineNormalizedBlock432 actualOrdinaryNoiseNormalizedLeft432
    actualOrdinaryNoiseNormalizedRight432 actualOrdinaryL0NormalizedLeft432 actualOrdinaryL0NormalizedRight432
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,smul_smul]
  rw [←pow_add]
  rfl

def actualQRelativeActionCost432 (κ C F:ℝ):ℝ:=4*(F+4*κ^2*C^2+4*C^2)

theorem actualOrdinaryBareQRelativeAssembly432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(p pR:HistMomentum)
    (C F δ:ℝ)(hC:0≤C)(hF:0≤F)
    (hFine:ActualPhysicalActionSquareBound432
      (actualOrdinaryBareFineNormalizedBlock432 steps step p pR-
        actualOrdinaryBareFineNormalizedBlock432 steps step pR pR) (F*δ^2))
    (hZL:ActualPhysicalActionSquareBound432 (actualOrdinaryNoiseNormalizedLeft432 step p pR) C)
    (hZR0:ActualPhysicalActionSquareBound432 (actualOrdinaryNoiseNormalizedRight432 step pR pR) C)
    (hΔZL:ActualPhysicalActionSquareBound432
      (actualOrdinaryNoiseNormalizedLeft432 step p pR-actualOrdinaryNoiseNormalizedLeft432 step pR pR) (C*δ^2))
    (hΔZR:ActualPhysicalActionSquareBound432
      (actualOrdinaryNoiseNormalizedRight432 step p pR-actualOrdinaryNoiseNormalizedRight432 step pR pR) (C*δ^2))
    (hLL:ActualPhysicalActionSquareBound432 (actualOrdinaryL0NormalizedLeft432 step p pR) C)
    (hLR0:ActualPhysicalActionSquareBound432 (actualOrdinaryL0NormalizedRight432 step pR pR) C)
    (hΔLL:ActualPhysicalActionSquareBound432
      (actualOrdinaryL0NormalizedLeft432 step p pR-actualOrdinaryL0NormalizedLeft432 step pR pR) (C*δ^2))
    (hΔLR:ActualPhysicalActionSquareBound432
      (actualOrdinaryL0NormalizedRight432 step p pR-actualOrdinaryL0NormalizedRight432 step pR pR) (C*δ^2)):
    ActualPhysicalActionSquareBound432
      (actualOrdinaryBareQNormalized432 steps step p pR-actualOrdinaryBareQNormalized432 steps step pR pR)
      (actualQRelativeActionCost432 step.κ C F*δ^2):=by
  have hZ:=actualPhysicalActionBoundMulDifference432 _ _ _ _ C δ hC hZL hZR0 hΔZL hΔZR
  have hL:=actualPhysicalActionBoundMulDifference432 _ _ _ _ C δ hC hLL hLR0 hΔLL hΔLR
  have hZ':=actualPhysicalActionBoundScale432 _ (step.κ:ℂ) _ hZ
  simp only [Complex.norm_real,sq_abs] at hZ'
  have h1:=actualPhysicalActionBoundAdd432 _ _ _ _ hFine hZ'
  have h2:=actualPhysicalActionBoundAdd432 _ _ _ _ h1 hL
  rw [actualOrdinaryBareQNormalizedSplit432,actualOrdinaryBareQNormalizedSplit432]
  have he:∀A B C A' B' C':Matrix (ActualOrdinaryAliasJointIndex432 step)
    (ActualOrdinaryAliasJointIndex432 step) ℂ,
    A+(step.κ:ℂ) • B+C-(A'+(step.κ:ℂ) • B'+C')=
      (A-A')+(step.κ:ℂ) • (B-B')+(C-C'):=by intros; rw [smul_sub]; abel
  rw [he]
  intro v
  have h:=h2 v
  unfold actualQRelativeActionCost432
  exact h.trans (by
    have hv:0≤actualAliasEuclideanNormSq432 v:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
    nlinarith [mul_nonneg (sq_nonneg δ) (mul_nonneg (sq_nonneg C) hv)])

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryBareQRelativeAssembly432
