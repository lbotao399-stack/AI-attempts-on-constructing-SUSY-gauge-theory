import Step05ActualNativeFinitePiLocalJetCap432
import Step05ActualNativeLocalBothCompositionPrice432

/-! Full finite ordered connector bank averaged with its exact
uniform draw weight. The averaging map is contractive in the Pi
sup norm and does not lose the draw cardinality. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators ContDiff Topology

def rawTopNativeUniformMeanCLM432 {D F:Type}[Fintype D]
    [NormedAddCommGroup F][NormedSpace ℝ F]:(D→F)→L[ℝ]F:=
  (Fintype.card D:ℝ)⁻¹ • ∑d:D,ContinuousLinearMap.proj d

theorem rawTopNativeUniformMeanCLMRead432 {D F:Type}[Fintype D]
    [NormedAddCommGroup F][NormedSpace ℝ F](v:D→F):
    rawTopNativeUniformMeanCLM432 v=(Fintype.card D:ℝ)⁻¹ • ∑d:D,v d:=by
  simp [rawTopNativeUniformMeanCLM432]

theorem rawTopNativeUniformMeanCLMNorm432 {D F:Type}[Fintype D][Nonempty D]
    [NormedAddCommGroup F][NormedSpace ℝ F]:
    ‖rawTopNativeUniformMeanCLM432 (D:=D) (F:=F)‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [rawTopNativeUniformMeanCLMRead432,one_mul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hcard:(0:ℝ)<Fintype.card D:=by exact_mod_cast Fintype.card_pos
  calc
    _≤(Fintype.card D:ℝ)⁻¹ * ∑d:D,‖v d‖:=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _≤(Fintype.card D:ℝ)⁻¹ * ∑_d:D,‖v‖:=by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _=>norm_le_pi_norm v d) (by positivity)
    _=‖v‖:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];field_simp

theorem rawTopNativeUniformMeanJet432 {D E F:Type}[Fintype D][Nonempty D]
    [NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]
    (f:E→D→F)(x:E)(k:ℕ)(B:ℝ)(hB:0≤B)
    (hf:∀d,ContDiffAt ℝ k (fun a=>f a d) x)
    (hJet:∀d,‖iteratedFDeriv ℝ k (fun a=>f a d) x‖≤B):
    ‖iteratedFDeriv ℝ k (fun a=>(Fintype.card D:ℝ)⁻¹ • ∑d:D,f a d) x‖≤B:=by
  let A:=rawTopNativeUniformMeanCLM432 (D:=D) (F:=F)
  have hs:ContDiffAt ℝ k f x:=contDiffAt_pi' hf
  have hF:=rawTopNativeFinitePiLocalJetCap432 f k x B hB hs hJet
  have he:(fun a=>(Fintype.card D:ℝ)⁻¹ • ∑d:D,f a d)=A∘f:=by
    funext a
    exact (rawTopNativeUniformMeanCLMRead432 (f a)).symm
  rw [he]
  refine (A.norm_iteratedFDeriv_comp_left hs (x:=x) (n:=k) le_rfl).trans ?_
  exact (mul_le_mul (rawTopNativeUniformMeanCLMNorm432 (D:=D) (F:=F)) hF (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (one_mul _)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeUniformMeanCLMNorm432
#print axioms Step17Source.Occupied.Marked.rawTopNativeUniformMeanJet432
