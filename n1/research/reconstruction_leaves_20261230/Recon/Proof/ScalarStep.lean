import Recon.Proof.FreeFacts
import Recon.Compose.FreeScalar
import Recon.Proof.RotMul
import Recon.Proof.LeftHom
import Recon.Proof.Count
import Recon.Proof.Special
import Recon.Proof.Indep
import Recon.Proof.RedTab
import Recon.Proof.Live
import Recon.Proof.Twelve
import Recon.Proof.FlowK
import Recon.Proof.Mean
import Recon.Proof.MeanLim
import Recon.Proof.Primitive
import Recon.Proof.VarWt
import Recon.Proof.Lowest
import Recon.Proof.WeightLim

/-! The leaf `ScalarStep` for the free multiplet. -/
namespace Recon
open Free LatticeDag.RingSplit

theorem scalarStep : ScalarStep FreeModel.freeM :=
  scalarStep_of freeFacts homotopy redQb Free.grade colour' weight split qbQ opeStable taylor ward shape (slope propDer) (integral shape cut') (parts cut')
    (sphere cut') propPlus contract' (flow (sphere cut') propPlus) (curl9 sorted) rotMul leftHom count special indep sorted redTab live twelve
    contractK (fun ck sr pp int => flowK ck sr pp int opeStable split Free.grade colour' special) mean meanLim primitive varWt lowest weightLim

end Recon
