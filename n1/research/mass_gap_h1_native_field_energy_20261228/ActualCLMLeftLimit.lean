import XuGap.FourGenerators
noncomputable section
open Filter Topology
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem actualCLM_left_tendsto (P : H →L[ℂ] H) {u : ℕ → H →L[ℂ] H}
    {v : H →L[ℂ] H} (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => P*u n) atTop (𝓝 (P*v)) := h.const_mul P
#print axioms XuGap.actualCLM_left_tendsto
end XuGap
