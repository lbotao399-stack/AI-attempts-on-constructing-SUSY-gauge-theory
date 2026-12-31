import ActualFirstStationaryMeasuredTensor432
import ActualFirstStationaryLiftKey432
import ActualStationaryGraphHav432
import ActualStationaryScalarHav432
import ActualFrameExpScalarAndChord432

/-! Actual first measured G1 -> averaged varying-H residual2 -> G2
and R/uf chain. Physical input is the true compound stationary tree
slice a_lin and a2 (full cubic force), before hard two-link lift.
This binds coefficients to the actual measured path bank, not an
arbitrary fitted stationary tensor. The full uncut a_lin/a2 input
proof remains a distinct native precision/force supplier. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}

/-- Actual stationary jets on the RAW hard fine field, parameterized
by centered output B. Both must come from the original complete
compound tree-slice, a2=μ2−J0 F2. They are not compression fit
parameters. Explicit native producer equality is required upstream. -/
structure ActualFirstStationaryHardJet432 (N M:ℕ+) where
  aLin:FirstStationaryPotential M→FirstStationaryPotential (N*2)
  a2:FirstStationaryPotential M→FirstStationaryPotential (N*2)

def actualFirstStationaryHardFineGerm432
    (T:ActualFirstStationaryHardJet432 N M)(B:FirstStationaryPotential M):Paper.GaugeField (N*2):=
  fun e=>HeldHaar.ownerLink (actualFrameExpGroup (fun c=>T.aLin B (e,c)+T.a2 B (e,c)))

/-- True hard two-link product, not a sum of first-link Lie values.
Consequently its differentiated degree2 includes the exact hard BCH
cross term. Centering is only the original physical coordinate map. -/
def actualFirstStationaryX0FromHardJet432 (L:ℕ)(cutF:Paper.Lattice N)
    (T:ActualFirstStationaryHardJet432 N M)(B:FirstStationaryPotential M):Paper.GaugeField N:=
  actualCenteredFineField N L cutF (Paper.fermionLinks (actualFirstStationaryHardFineGerm432 T B))

def actualFirstStationaryW0FromOutput432 (B:FirstStationaryPotential M):Paper.GaugeField M:=
  fun e=>HeldHaar.ownerLink (actualFrameExpGroup (fun c=>B (e,c)))

variable (L m:ℕ)(hL:0<L)(T:ActualFirstStationaryHardJet432 N M)
  (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
  (readX:(Paper.Lattice N×Fin 4)→List Read)
  (readC:(Paper.Lattice M×Fin 4)→List Read)
local notation "X0" => actualFirstStationaryX0FromHardJet432 L cutF T
local notation "W0" => actualFirstStationaryW0FromOutput432 (M:=M)
local notation "fc" => actualCenteredFineCut N L cutF
local notation "cc" => actualCenteredCoarseCut M cutC
local notation "rx" => (readX ∘ actualCenteredFineRead N L cutF)
local notation "ro" => (readC ∘ actualCenteredCoarseRead M cutC)

def actualFirstMeasuredY1FromHardJet432:ActualStationaryGraphTensor M 1:=
  firstStationaryMeasuredY1 L m hL X0 W0 fc cc η K a rx ro
    (fun _ _ _=>Equiv.refl _)

def actualFirstMeasuredG1FromHardJet432 (inc:ActualStationaryAxisIncidence M)
    (W:Paper.GaugeField M):ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualStationaryAveragedDegreeBank inc (ActualFirstStationaryLiftKey432 1 inc)
    (actualFirstStationaryLiftDecode432 inc) W cc
    (actualFirstMeasuredY1FromHardJet432 L m hL T cutF cutC η K a readX readC) ro L a

/-- G1 already fully averaged when passed into original full varying
projection before the measured second residual. Do not insert only
constant H(0) or average G1 after differentiating this residual. -/
def actualFirstMeasuredResidual2FromHardJet432 (inc:ActualStationaryAxisIncidence M):
    ActualStationaryGraphTensor M 2:=
  firstStationaryMeasuredResidual2 L m hL X0 W0 fc cc η K a rx ro
    (fun B=>actualFirstMeasuredG1FromHardJet432 L m hL T cutF cutC η K a readX readC inc (W0 B))
    (fun _ _ _=>Equiv.refl _)

def actualFirstMeasuredGoutFromHardJet432 (inc:ActualStationaryAxisIncidence M)
    (Wstar:Paper.GaugeField M):ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  (actualFirstMeasuredG1FromHardJet432 L m hL T cutF cutC η K a readX readC inc Wstar).add
    (actualStationaryAveragedDegreeBank inc (ActualFirstStationaryLiftKey432 2 inc)
      (actualFirstStationaryLiftDecode432 inc) Wstar cc
      (actualFirstMeasuredResidual2FromHardJet432 L m hL T cutF cutC η K a readX readC inc) ro L a)

/-- Negative actual compression log degree2 on exactly the same
periodicized stationary physical germ. Iin is zero at first. -/
def actualFirstMeasuredRoutFromHardJet432 (lo hi:ℝ):ActualStationaryScalarTensor M:=
  firstStationaryMeasuredScalar2 L m hL X0 W0 fc cc η K a rx ro lo hi
    (fun _ _=>Equiv.refl _) (fun _=>Equiv.refl _)

def actualFirstMeasuredUfFromHardJet432 (inc:ActualStationaryAxisIncidence M)(lo hi:ℝ):ℝ:=
  actualStationaryMeasuredUf inc
    (actualFirstMeasuredRoutFromHardJet432 L m hL T cutF cutC η K a readX readC lo hi)

end Step17Source.Occupied.Marked
