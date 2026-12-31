import Recon.Compose.Kernels
import Recon.Proof.ExpFactor
import Recon.Proof.ExpFamily
import Recon.Proof.Cutoff
import Recon.Proof.ConeDecay
import Recon.Proof.Transform
import Recon.Proof.Attach

/-! The actual old spectral positive-heat test exists by the
already ported pure kernel construction, which has no dependence
on any Wightman carrier, point limit, or physical model. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral
open GoT

theorem actualResidualHeatTestsExist : ∃ κ : ℝ→Test,Recon.IsHeat κ := by
  obtain ⟨β,hβ,κ,hκ,_⟩ := Recon.kernels_of_nodes
    (Recon.expFamily_of Recon.expFactor) Recon.cutoff Recon.coneDecay
    Recon.transform Recon.attach
  exact ⟨κ,β,hβ,hκ⟩

end TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral.actualResidualHeatTestsExist
