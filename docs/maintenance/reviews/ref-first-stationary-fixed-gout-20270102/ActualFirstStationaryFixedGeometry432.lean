import ActualFirstMeasuredStationaryFromProtectedTable432

/-! Same actual measured reference geometry at two copied fields:
the flat uncut stationary jet does not read nonflat z. This
source candidate binds the true fixed fitted graph tensor across
the actual copied physical curve; no alternate patch or fit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open scoped BigOperators Matrix
open Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
variable {U U':Paper.GaugeField (N*2)}
variable (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) U)
variable (T':ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) U')

/-- Only the literal data entries read by the uncut flat evaluator.
The recorded nonflat local stationary coordinates z_L/z_R and
physical copied field may differ. -/
def ActualFirstStationarySameGeometry432 : Prop:=
  ∀h b,
    let D:=T.data h b
    let D':=T'.data h b
    D.axis=D'.axis ∧ D.r0=D'.r0 ∧ D.member=D'.member ∧
    D.rootL=D'.rootL ∧ D.rootR=D'.rootR ∧ D.lift=D'.lift ∧
    D.σL=D'.σL ∧ D.σR=D'.σR

variable (g:ActualFirstStationarySameGeometry432 step hNM cutN T T')

theorem actualFirstTableStationaryQ1_sameGeometry432
    (h:ActualOrdinaryStationaryChannel)(A:FirstStationaryPotential(N*2)):
    actualFirstTableStationaryQ1_432 step hNM cutN cutOut U T h A=
    actualFirstTableStationaryQ1_432 step hNM cutN cutOut U' T' h A:=by
  funext e
  have hg:=g h (actualFirstStationaryNativeBond432 cutOut e.1)
  rcases hg with ⟨haxis,hr,hm,hL,hR,hl,hsl,hsr⟩
  simp only [actualFirstTableStationaryQ1_432,actualFirstTableStationaryRoster432]
  rw [haxis,hr,hm,hL,hR,hl,hsl,hsr]

theorem actualFirstTableStationaryQ2_sameGeometry432
    (h:ActualOrdinaryStationaryChannel)(A:FirstStationaryPotential(N*2)):
    actualFirstTableStationaryQ2_432 step hNM cutN cutOut U T h A=
    actualFirstTableStationaryQ2_432 step hNM cutN cutOut U' T' h A:=by
  funext e
  have hg:=g h (actualFirstStationaryNativeBond432 cutOut e.1)
  rcases hg with ⟨haxis,hr,hm,hL,hR,hl,hsl,hsr⟩
  simp only [actualFirstTableStationaryQ2_432,actualFirstTableStationaryRoster432]
  rw [haxis,hr,hm,hL,hR,hl,hsl,hsr]

local notation "E1" => actualFirstTableUncutE1_432 step hNM cutN cutOut U T
local notation "E1p" => actualFirstTableUncutE1_432 step hNM cutN cutOut U' T'
local notation "E2" => actualFirstTableUncutE2_432 step hNM cutN cutOut U T
local notation "E2p" => actualFirstTableUncutE2_432 step hNM cutN cutOut U' T'

theorem actualFirstTableUncutE1_sameGeometry432:E1=E1p:=by
  funext A B p
  rcases p with p|p
  · rfl
  · simp only [actualFirstTableUncutE1_432,
      actualFirstTableStationaryQ1_sameGeometry432 step hNM cutN cutOut T T' g]

theorem actualFirstTableUncutE2_sameGeometry432:E2=E2p:=by
  funext A B p
  rcases p with p|p
  · rfl
  · simp only [actualFirstTableUncutE2_432,
      actualFirstTableStationaryQ1_sameGeometry432 step hNM cutN cutOut T T' g,
      actualFirstTableStationaryQ2_sameGeometry432 step hNM cutN cutOut T T' g]

variable (tree:ActualStationaryPaperTree(N*2))
theorem actualFirstTableUncutStationaryHardJet_sameGeometry432:
    actualFirstTableUncutStationaryHardJet432 step hNM cutN cutOut U T tree=
      actualFirstTableUncutStationaryHardJet432 step hNM cutN cutOut U' T' tree:=by
  have h1:=actualFirstTableUncutE1_sameGeometry432 step hNM cutN cutOut T T' g
  have h2:=actualFirstTableUncutE2_sameGeometry432 step hNM cutN cutOut T T' g
  unfold actualFirstTableUncutStationaryHardJet432 actualFirstTableUncutAlinear432
    actualFirstTableUncutA2_432 actualFirstTableUncutForce2_432
    actualFirstTableUncutHtree432 actualFirstTableUncutLtree432
  rw [h1,h2]

variable {Read:Type}
variable (m:ℕ)(eta K a:ℝ)(readX:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)(inc:ActualStationaryAxisIncidence M)

theorem actualFirstMeasuredGout_sameGeometry432 (Wstar:Paper.GaugeField M):
    actualFirstMeasuredGoutFromProtectedTable432 step hNM m cutN cutOut U T tree
      eta K a readX readC inc Wstar=
    actualFirstMeasuredGoutFromProtectedTable432 step hNM m cutN cutOut U' T' tree
      eta K a readX readC inc Wstar:=by
  unfold actualFirstMeasuredGoutFromProtectedTable432
  rw [actualFirstTableUncutStationaryHardJet_sameGeometry432 step hNM cutN cutOut T T' g tree]

end Step17Source.Occupied.Marked
