import B7ActualOldBarePhysicalAPEntire432
import LatticeDag.Energy.Family

/-! Actual original bare A/P entire continuation with one common
true scalar. Real original physical normalization receipt remains
explicit here; no uniform retained physical size inferred. -/
noncomputable section
open Filter Topology Set LatticeGap LatticeDag LatticeDag.Energy
namespace B7ActualOldBarePartition

variable {fam:CouplingFamily}(S:Disk fam)
variable (W:ℕ→ℕ→ℂ→ℂ)
variable (A P:ℕ→ℕ→ℂ→ℂ)
variable (hA:∀i N,Differentiable ℂ (A i N))(hP:∀i N,Differentiable ℂ (P i N))

def commonScalarA (i N:ℕ)(z:ℂ):ℂ:=Complex.exp (-W i N z)*A i N (S.b i N z)
def commonScalarP (i N:ℕ)(z:ℂ):ℂ:=Complex.exp (-W i N z)*P i N (S.b i N z)

theorem actual_commonScalarA_hol
    (hW:∀i N,DifferentiableOn ℂ (W i N) (Metric.ball 0 S.R))
    (hb:∀i N,DifferentiableOn ℂ (S.b i N) (Metric.ball 0 S.R))(i N:ℕ):
    DifferentiableOn ℂ (commonScalarA S W A i N) (Metric.ball 0 S.R):=by
  unfold commonScalarA
  exact ((hW i N).neg.cexp).mul ((hA i N).comp_differentiableOn (hb i N))

theorem actual_commonScalarP_hol
    (hW:∀i N,DifferentiableOn ℂ (W i N) (Metric.ball 0 S.R))
    (hb:∀i N,DifferentiableOn ℂ (S.b i N) (Metric.ball 0 S.R))(i N:ℕ):
    DifferentiableOn ℂ (commonScalarP S W P i N) (Metric.ball 0 S.R):=by
  unfold commonScalarP
  exact ((hW i N).neg.cexp).mul ((hP i N).comp_differentiableOn (hb i N))

/-- Original same Disk F/FP: analytic normalized expressions supplied by
the literal old bare real identities and actual common scalar source.
Uniform retained volume bound is the remaining independent estimate. -/
theorem actual_original_partitionSize_from_hol_and_compensation
    (hW:∀i N,DifferentiableOn ℂ (W i N) (Metric.ball 0 S.R))
    (hb:∀i N,DifferentiableOn ℂ (S.b i N) (Metric.ball 0 S.R))
    (hFA:∀i N,S.F i N=commonScalarA S W A i N)
    (hFP:∀i N,S.FP i N=commonScalarP S W P i N)
    (hSize:∃C:ℝ,∀i N z,z∈Metric.ball (0:ℂ) S.R→
      ‖commonScalarA S W A i N z‖≤Real.exp (C*S.L i^4) ∧
      ‖commonScalarP S W P i N z‖≤Real.exp (C*S.L i^4)):
    PartitionSize S:=by
  obtain ⟨C,hC⟩:=hSize
  refine ⟨C,fun i N=>?_⟩
  rw [hFA,hFP]
  exact ⟨actual_commonScalarA_hol S W A hA hW hb i N,
    actual_commonScalarP_hol S W P hP hW hb i N, hC i N⟩

end B7ActualOldBarePartition
