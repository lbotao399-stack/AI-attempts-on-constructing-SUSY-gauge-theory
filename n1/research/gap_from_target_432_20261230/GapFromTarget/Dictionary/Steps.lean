import GapFromTarget.Dictionary.Recorded
import GapFromTarget.Dictionary.Fields
import GapFromTarget.Dictionary.Bounds
import GapFromTarget.Dictionary.One

/-!
# The clauses of the steps
-/

noncomputable section
open Complex MeasureTheory Filter Matrix GoT GoT.Theory
open Paper (Space Field IsChargeSequence)
open TargetReconstruction (Ops Wightman Regular ChargeLaws TargetLabels unit current)
open LatticeGap LatticeDag.Action
open scoped Topology InnerProductSpace SchwartzMap ContDiff ComplexConjugate

namespace GapFromTarget.Dictionary.Sector

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {F : TargetReconstruction.Theory V}
  (S : Sector o d δ δstar F) (j : (Field → ℂ) →ₗ[ℂ] V) (N : Names V)

theorem steps {o' : Ops (Field → ℂ)} {z y : ℂ} (hl : TargetLabels o o' j) (hg : Graded o j d δ δstar N)
    (hJ : ∀ α, N.J 0 α - j (current z y 3 (Fin.castAdd 2 α)) ∈ S.null)
    (hR : ∀ μ, o.star (N.R μ) - sg μ • N.R μ ∈ S.null)
    (hΘ : ∀ μ ν, o.star (N.Θ μ ν) - (sg μ * sg ν) • N.Θ μ ν ∈ S.null)
    (charge : ∀ α h, IsChargeSequence h → ∀ ψ ∈ F.words Set.univ, ∀ χ ∈ F.words Set.univ,
      Tendsto (fun R => ⟪(ψ : F.H), F.field (j (current z y 3 (Fin.castAdd 2 α))) (h R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ : F.H), S.Q α χ⟫_ℂ)) :
    GapFromTarget.Steps (S.theory j N) where
  toLabelSpacesWithDim := S.labelSpaces j N hg
  toLabelRotations := S.labelRotations j N hg
  toLocality := S.locality j N
  field_injective := S.field_injective j N
  field_bound := S.field_bound j N
  field_star v h h' hh ψ χ := S.field_star j N v h h' hh ψ χ
  field_der v μ h h' hh := S.field_der j N v μ h h' hh
  field_trans v y h h' hh ψ := S.field_trans j N v y h h' hh ψ
  field_lor v A A' h h' hA hh ψ := S.field_lor j N v A A' h h' hA hh ψ
  dense := S.dense j N
  δ_dim α n v hv := S.variation_dim j N hg α n v hv
  variation α v h := S.variation j N α v h
  φ_dim := (Submodule.mem_map_of_mem (f := S.null.mkQ) (hg.bilinear true) : S.null.mkQ (j (unit (.bilinear true))) ∈ (N.dim 6).map S.null.mkQ)
  R_dim μ := (Submodule.mem_map_of_mem (f := S.null.mkQ) (hg.axial μ) : S.null.mkQ (N.R μ) ∈ (N.dim 6).map S.null.mkQ)
  mirror := S.mirror j N hl hR hΘ
  one := S.one j N hl hJ charge

end GapFromTarget.Dictionary.Sector
