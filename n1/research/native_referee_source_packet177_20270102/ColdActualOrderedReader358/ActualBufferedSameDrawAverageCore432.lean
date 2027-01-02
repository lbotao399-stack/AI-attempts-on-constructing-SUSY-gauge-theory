import ActualBufferedCarrierProjected432
/-! Finite exact forest mean of projected carrier read. The
specific original physical carrier equation is used by the client;
this isolates only the real CLM/finite sum identity. -/
namespace Paper
open Finset
noncomputable section
set_option maxHeartbeats 400000
variable {I V W:Type*}[Fintype I][NormedAddCommGroup V][NormedSpace ℝ V]
variable [NormedAddCommGroup W][NormedSpace ℝ W]
theorem actualBufferedMeanReadCore432(a:V→L[ℝ]ℂ)(c:W→L[ℝ]ℂ)(ρ:ℝ)
    (H:I→V)(J:I→W)(hF:∀F,a (H F)=ρ • c (J F)):
    a ((Fintype.card I:ℝ)⁻¹ • ∑ F,H F)=ρ • c ((Fintype.card I:ℝ)⁻¹ • ∑ F,J F):=by
  rw [map_smul,map_smul,map_sum,map_sum,smul_sum]
  simp_rw [hF]
  rw [←smul_sum,←smul_sum,smul_comm ((Fintype.card I:ℝ)⁻¹)]
end
end Paper
#print axioms Paper.actualBufferedMeanReadCore432
