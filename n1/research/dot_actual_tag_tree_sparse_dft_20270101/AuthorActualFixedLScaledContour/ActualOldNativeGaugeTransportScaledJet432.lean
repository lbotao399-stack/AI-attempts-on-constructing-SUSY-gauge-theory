import ActualOldNativeGaugeTransportJetOrder432
import Step05ActualNativeLocalLinearJetNormAt432
/-! Actual physical input scaled by the original small field t.
Every nonempty fixed-order adjoint path jet gains one t (indeed
t^k) at the true field, uniformly in periods. Local root weights
can be further applied to each actual direction, separately. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff

theorem actualOldNativeGaugeTransportScaledJet432(K:ℕ):
    ∃C D:ℝ,1≤C∧1≤D∧∀(n:ℕ)[NeZero n],∀(U:Config n)(x:Site n)(p:List Step)(a b:Fin 3)
      (t:ℝ),0<t→
      ContDiff ℝ ⊤ (fun A:ActualFrameInput n=>gaugeTransportEntry
        (actualOldPhysicalInsertedField432 U (t•A)) x p a b)∧
      ∀k:ℕ,k≤K→
      ‖iteratedFDeriv ℝ k (fun A:ActualFrameInput n=>gaugeTransportEntry
        (actualOldPhysicalInsertedField432 U (t•A)) x p a b) 0‖≤
        C*(3*((p.length:ℝ)+1)*D*t)^k:=by
  obtain ⟨D,hD,hprice⟩:=actualOldNativeGaugeTransportJetOrder432 K
  let C:=1+∑a:Fin 3,‖rawTopColorCoeffCLM432 a‖
  have hC:1≤C:=by
    unfold C
    linarith [Finset.sum_nonneg (fun a (_:a∈Finset.univ)=>norm_nonneg (rawTopColorCoeffCLM432 a))]
  have hcol(a:Fin 3):‖rawTopColorCoeffCLM432 a‖≤C:=by
    have h:=Finset.single_le_sum (f:=fun a:Fin 3=>‖rawTopColorCoeffCLM432 a‖)
      (fun a _=>ContinuousLinearMap.opNorm_nonneg _) (Finset.mem_univ a)
    unfold C;linarith
  refine ⟨C,D,hC,hD,?_⟩
  intro n _ U x p a b t ht
  let F:=fun A:ActualFrameInput n=>gaugeTransportEntry (actualOldPhysicalInsertedField432 U A) x p a b
  let P:ActualFrameInput n→L[ℝ]ActualFrameInput n:=t•ContinuousLinearMap.id ℝ _
  have hF:ContDiff ℝ ⊤ F:=(hprice n U x p a b).1
  change ContDiff ℝ ⊤ (F∘P)∧_
  refine ⟨hF.comp P.contDiff,?_⟩
  intro k hk
  change ‖iteratedFDeriv ℝ k (F∘P) 0‖≤_
  rw [rawTopNativeLocalLinearJetPullbackAt432 P F 0 k (by rw [map_zero]; exact (hF.of_le (by simp)).contDiffAt)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,map_zero]
  rw [mul_pow]
  have hP:‖P‖≤t:=by
    apply ContinuousLinearMap.opNorm_le_bound _ ht.le
    intro z
    change ‖t•z‖≤t*‖z‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  have h0:‖iteratedFDeriv ℝ k F 0‖≤C*(3*((p.length:ℝ)+1)*D)^k:=
    ((hprice n U x p a b).2 0 (by simp) k hk).trans
      (mul_le_mul_of_nonneg_right (hcol a) (by positivity))
  exact (mul_le_mul h0 (pow_le_pow_left₀ (norm_nonneg _) hP _)
    (pow_nonneg (norm_nonneg _) _) (by positivity)).trans_eq (by ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaugeTransportScaledJet432
