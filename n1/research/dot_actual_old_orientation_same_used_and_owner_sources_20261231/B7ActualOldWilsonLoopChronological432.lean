import B7ActualOldLoopStationaryAbsolutePolynomial432
import ActualFlagshipBareWilsonTopC3C4Initializer432

/-! Original OLD Wilson deterministic loop together with the
same C3/C4 chronological mesh source. Actual admitted ideal
tree slice per mesh required. The period limit, Ward/order
conditions, Fourier moments and analytic interval bounds are
the original mathematical receipts; limUnder is not a proof.
No independent fitted r2 or selected cut covariance. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Filter
open scoped BigOperators Matrix Topology
abbrev ActualOldLoopC2LiftedBank432:=
  (Fin 4→ℤ)→(Fin 2→ActualStationaryPlane)→ℝ
abbrev ActualOldLoopLinkCover432:=
  (Fin 4→ℤ)→(Fin 2→Fin 4)→ℝ

def actualOldLoopPriorFromLifted432 {N:ℕ+}
    (r:ActualOldLoopC2LiftedBank432)
    (k:ActualOldLoopC2CoverKey432 N×ActualStationaryHChannel):ActualOldLoopC2Record432 N:=
  actualOldLoopC2HRecord432 k.2 (actualOldLoopC2CoverRecord432 r k.1)

structure ActualOldLoopStage432 where
  classical:ActualFlagshipBareRectStage432
  tree:∀i,ActualStationaryPaperTree (classical.meshes.fine i)

variable (J:ActualOldLoopStage432)
variable (s:ActualFlagshipBareRectHistoryState432)
variable (old2:ActualOldLoopC2LiftedBank432)

def actualOldLoopStageFinitePrecision432
    (z:Fin 4→ℤ)(a:Fin 2→Fin 4)(i:ℕ):ℝ:=
  let C:=J.classical
  let x:Paper.Lattice (C.meshes.coarse i):=fun μ=>(z μ:ZMod (C.meshes.coarse i).val)
  actualOldLoopStationaryPrecision432 s.1 C.step C.row
    (actualFlagshipBareRectData432 C.step C.meshes i) (C.meshes.cutF i) (J.tree i)
    (actualOldLoopPriorFromLifted432 (N:=C.meshes.fine i) old2)
    (actualClassicalC3NextPrior432 (M:=C.meshes.fine i) s.2.1)
    (actualClassicalC4NextPrior432 (M:=C.meshes.fine i) s.2.2)
    ((x,a 0),0) ((0,a 1),0)

def actualOldLoopStageFiniteKinetic432
    (z:Fin 4→ℤ)(a:Fin 2→Fin 4)(i:ℕ):ℝ:=
  let C:=J.classical
  let x:Paper.Lattice (C.meshes.coarse i):=fun μ=>(z μ:ZMod (C.meshes.coarse i).val)
  actualOldLoopOutputBasePrecision432 s.1 C.step C.row
    ((x,a 0),0) ((0,a 1),0)

def actualOldLoopStageCoverPrecision432:ActualOldLoopLinkCover432:=
  fun z a=>limUnder atTop (actualOldLoopStageFinitePrecision432 J s old2 z a)

def actualOldLoopStageCoverKinetic432:ActualOldLoopLinkCover432:=
  fun z a=>limUnder atTop (actualOldLoopStageFiniteKinetic432 J s z a)

/-- The p_0^2 coefficient for transverse direction 1 from the
actual anchored Fourier coefficient (one fixed color).
The same -1/2 moment factor cancels in the ratio. Required
actual output metric kinetic coefficient is strictly positive. -/
def actualOldLoopTransverseSecondMoment432(K:ActualOldLoopLinkCover432):ℝ:=
  ∑' z:Fin 4→ℤ,(z 0:ℝ)^2*K z (fun _=>1)

def actualOldLoopStageAlpha432:ℝ:=
  actualOldLoopTransverseSecondMoment432 (actualOldLoopStageCoverPrecision432 J s old2)/
    actualOldLoopTransverseSecondMoment432 (actualOldLoopStageCoverKinetic432 J s)

def actualOldLoopStageResidualAction432:ActualOldLoopLinkCover432:=
  fun z a=>(actualOldLoopStageCoverPrecision432 J s old2 z a-
    actualOldLoopStageAlpha432 J s old2*actualOldLoopStageCoverKinetic432 J s z a)/2

def actualOldLoopStageNext432:ActualOldLoopC2LiftedBank432:=
  actualOldLoopC2SymCover432 (actualOldLoopStageResidualAction432 J s old2)

structure ActualOldWilsonLoopChronologicalState432 where
  classical:ActualFlagshipBareRectHistoryState432
  loop:ActualOldLoopC2LiftedBank432
  kinetic:List ℝ

def actualOldWilsonLoopInitial432
    (row:ActualOrdinaryRowConstants)(top:ActualFlagshipWilsonTopFamily432):
    ActualOldWilsonLoopChronologicalState432:=
  ⟨actualFlagshipBareRectWilsonInitial432 row top,fun _ _=>0,[]⟩

def actualOldWilsonLoopAdvance432
    (state:ActualOldWilsonLoopChronologicalState432)(J:ActualOldLoopStage432):
    ActualOldWilsonLoopChronologicalState432:=
  { classical:=actualFlagshipBareRectAdvance432 state.classical J.classical
    loop:=actualOldLoopStageNext432 J state.classical state.loop
    kinetic:=state.kinetic++[actualOldLoopStageAlpha432 J state.classical state.loop] }

def actualOldWilsonLoopChronological432
    (row:ActualOrdinaryRowConstants)(top:ActualFlagshipWilsonTopFamily432)
    (stages:List ActualOldLoopStage432):ActualOldWilsonLoopChronologicalState432:=
  stages.foldl actualOldWilsonLoopAdvance432 (actualOldWilsonLoopInitial432 row top)

theorem actualOldWilsonLoopClassicalAgreement432
    (row:ActualOrdinaryRowConstants)(top:ActualFlagshipWilsonTopFamily432)
    (stages:List ActualOldLoopStage432):
    (actualOldWilsonLoopChronological432 row top stages).classical=
      actualFlagshipBareRectWilsonChronological432 row top (stages.map ActualOldLoopStage432.classical):=by
  have h (ls:List ActualOldLoopStage432)(s:ActualOldWilsonLoopChronologicalState432):
      (ls.foldl actualOldWilsonLoopAdvance432 s).classical=
      (ls.map ActualOldLoopStage432.classical).foldl actualFlagshipBareRectAdvance432 s.classical:=by
    induction ls generalizing s with
    | nil=>rfl
    | cons j ls ih=>
      simp only [List.foldl_cons,List.map_cons]
      rw [ih]
      rfl
  exact h stages (actualOldWilsonLoopInitial432 row top)

end Step17Source.Occupied.Marked
