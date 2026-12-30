import Recon.Compose.Poincare
import Recon.Proof.KAK
import Recon.Proof.AxisTurn
import Recon.Proof.RankOne
import Recon.Proof.BoostTranslation
import Recon.Proof.AssembleDone
import Recon.Proof.LocalGroup
import Recon.Proof.RigidGram
import Recon.Proof.ParamSmooth
import Recon.Proof.LetterSmooth
import Recon.Proof.OrbitGram
import Recon.Proof.GramSmooth
import Recon.Proof.OrbitSmooth
import Recon.Proof.OrbitCont
import Recon.Proof.OrbitTangent
import Recon.Proof.PiecesExist
import Recon.Proof.PieceLaws
import Recon.Proof.HoloDer
import Recon.Proof.StripTools
import Recon.Proof.StripDer
import Recon.Proof.SpinFrame
import Recon.Proof.MotionFrame

/-! # The leaf `PoincareAction` -/

namespace Recon

theorem orbitGram : OrbitGram := orbitGram_of (letterSmooth_of paramSmooth)

theorem orbitSmooth : OrbitSmooth := orbitSmooth_of orbitGram gramSmooth

theorem orbitTangent : OrbitTangent := orbitTangent_of orbitGram orbitSmooth

theorem stripDer : StripDer := stripDer_of orbitSmooth holoDer

theorem piecesExist : PiecesExist := piecesExist_of localGroup unitaryOfGram rigidGram orbitSmooth

theorem pieceLaws : PieceLaws := pieceLaws_of (orbitCont_of orbitGram) orbitSmooth

theorem spinFrameExists : SpinFrameExists := spinFrameExists_of orbitSmooth orbitTangent stripDer stripMem graphClosed

theorem motionFrameExists : MotionFrameExists := motionFrameExists_of orbitSmooth orbitTangent stripDer stripMem graphClosed

/-- The translations and the Lorentz group act on the Hilbert space of the words, with the spectrum in the forward cone. -/
theorem poincareAction : LatticeDag.FieldNodes.PoincareAction :=
  poincareAction_of_nodes piecesExist pieceLaws spinFrameExists rankOne motionFrameExists boostTranslation assemble kak axisTurn orbitSmooth

end Recon
