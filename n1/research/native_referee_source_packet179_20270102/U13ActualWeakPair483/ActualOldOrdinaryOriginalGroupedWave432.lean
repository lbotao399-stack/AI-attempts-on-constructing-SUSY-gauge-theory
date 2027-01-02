import ActualOldOrdinaryOriginalGroupedProduct432
import ActualOldOrdinaryOriginalCompressionPaths432
import Mathlib.Analysis.Complex.Exponential
/-! Literal active wave on original rectangular S/S† leaves.
The zero-wave paired shape retains all paths. Before resolving color,
the extra wave is exactly an original scalar difference times the
same flat color block transported on its canonical physical lift. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000
variable {I J Read:Type}

theorem actualOldOrdinaryOriginalWaveScalarSmall432(z:ℂ)(hz:‖z‖≤1):
    ‖Complex.exp (z/2)-1‖≤‖z‖ ∧ ‖Complex.exp (z/2)‖≤Real.exp (1/2) ∧
    ‖Complex.exp (star z/2)-1‖≤‖z‖ ∧ ‖Complex.exp (star z/2)‖≤Real.exp (1/2):=by
  have h(q:ℂ)(hq:‖q‖≤1):‖Complex.exp (q/2)-1‖≤‖q‖ ∧ ‖Complex.exp (q/2)‖≤Real.exp (1/2):=by
    have hhalf:‖q/2‖=‖q‖/2:=by rw [norm_div];norm_num
    have hh:‖q/2‖≤1:=by rw [hhalf];linarith [norm_nonneg q]
    constructor
    · exact (Complex.norm_exp_sub_one_le hh).trans_eq (by rw [hhalf];ring)
    · rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      exact (Complex.re_le_norm _).trans (by rw [hhalf];linarith)
  have h1:=h z hz
  have h2:=h (star z) (by simpa using hz)
  exact ⟨h1.1,h1.2,by simpa using h2.1,h2.2⟩

theorem actualOldOrdinaryOriginalGroupedWaveEq432(N:ℕ)
    (A F:ActualCountableColorPath I J Read)(h:∀i j,A.Path i j≃F.Path i j)
    (site:I→Fin 4→ZMod N)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(z:ℂ)(i:I)(j:J)(p:A.Path i j):
    let R:=actualOldOrdinaryOriginalGroupedEnd432 N A F h site U readF a
    let D:=actualOldOrdinaryOriginalGroupedEnd432 N (A.scale (Complex.exp (z/2))) F h site U readF a
    let g:=actualOldOrdinaryOriginalPathTransport432 N U (site i) (canonicalRoute (A.lift i j p))
    D.coeff i j p=Complex.exp (z/2)•R.coeff i j p+
      (Complex.exp (z/2)-1)•(F.coeff i j (h i j p)*adMatrix g):=by
  dsimp only []
  unfold actualOldOrdinaryOriginalGroupedEnd432 ActualCountableColorPath.scale
  dsimp only []
  simp [smul_sub,sub_smul]

theorem actualOldOrdinaryOriginalGroupedWaveEntry432(N:ℕ)
    (A F:ActualCountableColorPath I J Read)(h:∀i j,A.Path i j≃F.Path i j)
    (site:I→Fin 4→ZMod N)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(z:ℂ)(hz:‖z‖≤1)(i:I)(j:J)(p:A.Path i j)
    (b:ℂ)(hb:F.coeff i j (h i j p)=b•(1:ActualColorBlock))(c e:Fin 3):
    let R:=actualOldOrdinaryOriginalGroupedEnd432 N A F h site U readF a
    let D:=actualOldOrdinaryOriginalGroupedEnd432 N (A.scale (Complex.exp (z/2))) F h site U readF a
    ‖D.coeff i j p c e‖≤Real.exp (1/2)*‖R.coeff i j p c e‖+‖z‖*‖b‖:=by
  dsimp only []
  rw [actualOldOrdinaryOriginalGroupedWaveEq432 N A F h site U readF a z i j p,hb,smul_mul_assoc,Matrix.one_mul]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have hw:=actualOldOrdinaryOriginalWaveScalarSmall432 z hz
  have hg:=actualOldOrdinaryOriginalAdjointEntry432
    (actualOldOrdinaryOriginalPathTransport432 N U (site i) (canonicalRoute (A.lift i j p))) c e
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hw.2.1 (norm_nonneg _)
  · rw [norm_mul,norm_mul]
    exact mul_le_mul hw.1 (mul_le_of_le_one_right (norm_nonneg _) hg) (by positivity) (norm_nonneg _)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalWaveScalarSmall432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedWaveEq432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedWaveEntry432
