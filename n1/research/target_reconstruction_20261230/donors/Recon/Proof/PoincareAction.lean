import Recon.Proof.AssembleDone
import Recon.Proof.AxisTurn
import Recon.Proof.BoostTranslation
import Recon.Proof.GramSmooth
import Recon.Proof.HoloDer
import Recon.Proof.LetterSmooth
import Recon.Proof.LocalGroup
import Recon.Proof.MotionFrame
import Recon.Proof.OrbitCont
import Recon.Proof.OrbitGram
import Recon.Proof.OrbitTangent
import Recon.Proof.ParamSmooth
import Recon.Proof.PieceLaws
import Recon.Proof.PiecesExist
import Recon.Proof.RankOne
import Recon.Proof.RigidGram
import Recon.Proof.StripTools

/-! # The leaf `PoincareAction` -/

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

theorem orbitGram : OrbitGram Label := orbitGram_of (letterSmooth_of paramSmooth)

theorem orbitSmooth : OrbitSmooth Label := orbitSmooth_of orbitGram gramSmooth

theorem orbitTangent : OrbitTangent Label := orbitTangent_of orbitGram orbitSmooth

theorem stripDer : StripDer Label := stripDer_of orbitSmooth holoDer

theorem piecesExist : PiecesExist Label := piecesExist_of localGroup unitaryOfGram rigidGram orbitSmooth

theorem pieceLaws : PieceLaws Label := pieceLaws_of (orbitCont_of orbitGram) orbitSmooth

theorem spinFrameExists : SpinFrameExists Label := spinFrameExists_of orbitSmooth orbitTangent stripDer stripMem graphClosed

theorem motionFrameExists : MotionFrameExists Label := motionFrameExists_of orbitSmooth orbitTangent stripDer stripMem graphClosed

/-- The translations and the Lorentz group act on the Hilbert space of the words, with the spectrum in the forward cone. -/
theorem poincareAction : LatticeDag.FieldNodes.PoincareAction Label :=
  poincareAction_of_nodes piecesExist pieceLaws spinFrameExists rankOne motionFrameExists boostTranslation assemble kak axisTurn orbitSmooth

end Recon
