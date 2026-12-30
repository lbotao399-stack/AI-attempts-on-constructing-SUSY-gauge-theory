# Optional compatibility check against draft #2004

The main modules have no import from that branch. This separate test is compiled
only by the `--draft` run, using five files taken locally from
[the exact draft head](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3d33ae40ba5152704ccb1af67692cca728fc53b7/n1/research/overlap_adjoint_20261205/SelectedSector).
The test uses the actual declaration of `TrialCorrection` in
`MatchedScale/TailAnalytic.lean` and `solved_holomorphic` in
`Representatives/CurveFit.lean`. Each SHA-256 is in `DRAFT.tsv`.

The constructor has no argument for a completed fit. It consumes only the
schedule, the one-step identifications and the source. In the second test,
a downstream packet using the draft's zero extension (as in
`MatchedScale/RawFit.lean`) is given. We supply its required on-box
identification and obtain the state conclusion without assuming the solution
is holomorphic. That last input is provided by the draft theorem.

```lean
import FittedCoupling.Trial
import SelectedSector.TailAnalytic
import SelectedSector.CurveFit

noncomputable section

open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03TrajectoryPacket948
open XuGap.ActualU03FitReality948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948 XuGap.SelectedSector

namespace FittedCoupling

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [StarAddMonoid E] [CompleteSpace E] [NormedStarGroup E] {T : TrialSource n E}

def asCorrection {c : Trial n} {r : Fin (n+1) → ℝ} {d : ℕ → ℝ}
    (S : Schedule E c r d) (h : Presents S.toLocalArrays T) :
    TrialCorrection n c r d where
  delta := T.delta
  bound j hj b hb := (correction_point S h j hj b hb).1
  real j hj b hb := (correction_point S h j hj b hb).2
  line := correction_line S h

theorem draft_matches (P : OriginalFit n) (S : Schedule E P.c P.R P.d)
    (h : Presents S.toLocalArrays T) (he : P.delta = (asCorrection S h).extended) :
    Matches P T.delta := by
  apply matches_of_tail
  intro j hj b hb
  rw [he]
  exact (asCorrection S h).same hj hb

theorem draft_states (P : OriginalFit n) (S : Schedule E P.c P.R P.d)
    (h : Presents S.toLocalArrays T) (he : P.delta = (asCorrection S h).extended) :
    ∀ s : Fin (n+1), Tracks (targetDisk P) (S.room s).domain
      (fun z => states T (solved P z) s) (fun z => states T (conjugate (solved P z)) s) :=
  (physical_states P S h (draft_matches P S h he) (solved_holomorphic P)).1

end FittedCoupling

#print axioms FittedCoupling.asCorrection
#print axioms FittedCoupling.draft_matches
#print axioms FittedCoupling.draft_states
```

This tests the interface with its original binders, independently of the rest
of the draft. It does not compile an entire pending PR or assume its eventual
acceptance.
