import LatticeDag.Split.Charges.Dilation
import Recon.Proof.DilFluxPoint
import Recon.Proof.DilFluxKernel
import Recon.Proof.DilCutFree
import Recon.Proof.DilFamilyBound
import Recon.Proof.DilVanish
import Recon.Proof.DilPointAct
import Recon.Proof.DilSmearedAct
import Recon.Proof.DilEvenAct

/-! # The leaf `LinearDilation` from its parts -/

namespace Recon

open Recon.Flow

theorem linearDilation : LatticeDag.Flow.LinearDilation := by
  intro T K ω b cl R L sep sh w cons tr hΘ
  obtain ⟨Δ, h⟩ := pointAct fluxPoint cutFree (vanish cutFree fluxKernel familyBound) T K ω b cl R L sh (fun μ ν => (hΘ μ ν).1) cons tr
  refine ⟨Δ, fun u hu pu => ?_⟩
  have d := smearedAct T K ω cl R L w u _ pu (h u hu pu).2
  exact ⟨(h u hu pu).1, evenAct T K ω cl R sep (fun μ ν => (hΘ μ ν).2) u _ pu d, d⟩

end Recon
