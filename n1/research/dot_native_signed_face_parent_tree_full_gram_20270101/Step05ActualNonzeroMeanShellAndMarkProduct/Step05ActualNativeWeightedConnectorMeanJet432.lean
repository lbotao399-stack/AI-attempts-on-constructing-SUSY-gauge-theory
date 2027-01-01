import Step05ActualNativeFixedUniformMeanJet432

/-! The actual decoder pushforward mean uses nonnegative weights of
unit total mass, even when several physical draws decode to the
same TagB. A real-linear contractive weighted mean preserves the
true connector's derivative bound without cardinal inflation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators ContDiff Topology

def rawTopNativeWeightedMeanCLM432 {D F:Type}[Fintype D]
    [NormedAddCommGroup F][NormedSpace ℝ F](w:D→ℝ):(D→F)→L[ℝ]F:=
  ∑d:D,w d • ContinuousLinearMap.proj d

theorem rawTopNativeWeightedMeanRead432 {D F:Type}[Fintype D]
    [NormedAddCommGroup F][NormedSpace ℝ F](w:D→ℝ)(f:D→F):
    rawTopNativeWeightedMeanCLM432 w f=∑d:D,w d • f d:=by
  simp [rawTopNativeWeightedMeanCLM432]

theorem rawTopNativeWeightedMeanNorm432 {D F:Type}[Fintype D]
    [NormedAddCommGroup F][NormedSpace ℝ F](w:D→ℝ)(hw:∀d,0≤w d)(h1:∑d:D,w d=1):
    ‖rawTopNativeWeightedMeanCLM432 (F:=F) w‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  rw [rawTopNativeWeightedMeanRead432,one_mul]
  calc
    _≤∑d:D,‖w d • f d‖:=norm_sum_le _ _
    _=∑d:D,w d*‖f d‖:=Finset.sum_congr rfl fun d _=>by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw d)]
    _≤∑d:D,w d*‖f‖:=Finset.sum_le_sum fun d _=>mul_le_mul_of_nonneg_left (norm_le_pi_norm f d) (hw d)
    _=‖f‖:=by rw [←Finset.sum_mul,h1,one_mul]

theorem rawTopNativeWeightedMeanJet432 {D E F:Type}[Fintype D]
    [NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]
    (w:D→ℝ)(hw:∀d,0≤w d)(h1:∑d:D,w d=1)
    (f:E→D→F)(x:E)(k:ℕ)(B:ℝ)(hB:0≤B)
    (hf:∀d,ContDiffAt ℝ k (fun a=>f a d) x)
    (hJet:∀d,‖iteratedFDeriv ℝ k (fun a=>f a d) x‖≤B):
    ‖iteratedFDeriv ℝ k (fun a=>∑d:D,w d • f a d) x‖≤B:=by
  let A:=rawTopNativeWeightedMeanCLM432 (F:=F) w
  have hs:ContDiffAt ℝ k f x:=contDiffAt_pi' hf
  have hF:=rawTopNativeFinitePiLocalJetCap432 f k x B hB hs hJet
  have he:(fun a=>∑d:D,w d • f a d)=A∘f:=by
    funext a
    exact (rawTopNativeWeightedMeanRead432 w (f a)).symm
  rw [he]
  refine (A.norm_iteratedFDeriv_comp_left hs (x:=x) (n:=k) le_rfl).trans ?_
  exact (mul_le_mul (rawTopNativeWeightedMeanNorm432 (F:=F) w hw h1) hF (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (one_mul _)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeWeightedMeanNorm432
#print axioms Step17Source.Occupied.Marked.rawTopNativeWeightedMeanJet432
