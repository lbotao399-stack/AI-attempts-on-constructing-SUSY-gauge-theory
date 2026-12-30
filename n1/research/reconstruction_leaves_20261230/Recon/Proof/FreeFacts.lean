import Recon.Compose.Free
import Recon.Proof.Homotopy
import Recon.Proof.RedQb
import Recon.Proof.Grade
import Recon.Proof.Colour
import Recon.Proof.Weight
import Recon.Proof.Split
import Recon.Proof.QbQ
import Recon.Proof.Euler
import Recon.Proof.OpeStable
import Recon.Proof.Taylor
import Recon.Proof.PropDer
import Recon.Proof.Shape
import Recon.Proof.Slope
import Recon.Proof.Cut
import Recon.Proof.Integral
import Recon.Proof.Parts
import Recon.Proof.Sphere
import Recon.Proof.PropPlus
import Recon.Proof.Contract
import Recon.Proof.Flow
import Recon.Proof.Sorted
import Recon.Proof.One
import Recon.Proof.Chi
import Recon.Proof.Low8
import Recon.Proof.Curl9

/-! The leaf `FreeFacts` for the free multiplet. -/
namespace Recon
open Free LatticeDag.RingSplit

theorem freeFacts : FreeFacts FreeModel.freeM :=
  freeFacts_of homotopy redQb Free.grade colour' weight split qbQ euler opeStable taylor ward propDer shape slope cut' integral parts sphere propPlus
    contract' flow sorted one chi' low8 curl9

end Recon
