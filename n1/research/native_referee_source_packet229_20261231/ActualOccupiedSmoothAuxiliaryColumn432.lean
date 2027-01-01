import ActualOccupiedBandGroupedError432
import ActualOccupiedRegularDualColumnSymbol432
import ActualFirstHardTwoOwnerInput432

/-! Literal smooth auxiliary column (118.12) used in occupied
rectangular substitution. Four uniform centered offsets, each with
its own occurrence (not a probability of choosing a path after
seeing the field); one 24-order transport on their total displacement.
The first physical fine argument is doubled and its path uses two
positive stored links per matter step. AP sign is on matter slots
only. Native source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
open OriginalActualCompletePathMatrix948
open Matrix
open scoped BigOperators Matrix

abbrev ActualSmoothOffsetChoice (L:ℕ):=Fin 4→Fin 4→Fin L
abbrev ActualSmoothPathChoice (L:ℕ):=ActualSmoothOffsetChoice L×Equiv.Perm (Fin 4)

def actualSmoothTotalOffset (L:ℕ)(d:ActualSmoothOffsetChoice L):LiftVector:=
  fun i=>∑a:Fin 4,((d a i).val:ℤ)-4*(((L-1)/2:ℕ):ℤ)

def actualSmoothRoot {N M:ℕ+}(L:ℕ)(y:Paper.Lattice M):Paper.Lattice N:=
  fun i=>(L*(y i).val+(L-1)/2:ℕ)

def actualSmoothPathRoute (L:ℕ)(p:ActualSmoothPathChoice L):List Step:=
  actualOccupiedOrderedRoute (actualSmoothTotalOffset L p.1) p.2

def actualDoubledMatterPath :List Step→List Step
  | []=>[]
  | s::p=>s::s::actualDoubledMatterPath p

theorem actualDoubledMatterPath_length (p:List Step):
    (actualDoubledMatterPath p).length=2*p.length:=by
  induction p <;> simp [actualDoubledMatterPath,*] <;> omega

/-- Row fine, column coarse: physical S† at real wave=0. The four
boxes give each path coefficient L^{3/2}/L^{16}; average of 24
coordinate orders. No second L^-4 or L^4 for the aliases. -/
def actualSmoothColumnScalar (L:ℕ):ℂ:=
   ((L:ℝ)*Real.sqrt L:ℝ)/((L:ℂ)^16*24)

variable {N M:ℕ+}
def actualSmoothMIDColumnPathCoeff (L:ℕ)(Vf:Paper.GaugeField N)
    (cut:Paper.Lattice N)(x:Paper.Component N)(y:Paper.Component M)
    (p:ActualSmoothPathChoice L):ℂ:=
  let route:=actualSmoothPathRoute L p
  if actualOccupiedPaperRouteEnd x.1 route=actualSmoothRoot L y.1 ∧ x.2.1=y.2.1 then
    actualSmoothColumnScalar L*actualOccupiedPaperAP cut x.1 route*
      Paper.adjoint (actualOccupiedPaperTransport Vf x.1 route) x.2.2 y.2.2
  else 0

/-- Actual target first hard-two physical path, on fixed clipped
relative fine links. The root fineSite is the odd gauge node, not
an adjacent hard half-link or a new stochastic coordinate. -/
def actualSmoothFirstColumnPathCoeff (L:ℕ)(Vf:Paper.GaugeField (N*2))
    (cut:Paper.Lattice N)(x:Paper.Component N)(y:Paper.Component M)
    (p:ActualSmoothPathChoice L):ℂ:=
  let route:=actualSmoothPathRoute L p
  if actualOccupiedPaperRouteEnd x.1 route=actualSmoothRoot L y.1 ∧ x.2.1=y.2.1 then
    actualSmoothColumnScalar L*actualOccupiedPaperAP cut x.1 route*
      Paper.adjoint (actualOccupiedPaperTransport Vf (Paper.fineSite x.1)
         (actualDoubledMatterPath route)) x.2.2 y.2.2
  else 0

def actualSmoothFirstColumnRead (L:ℕ)(x:Paper.Component N)(p:ActualSmoothPathChoice L):
    List (Paper.Lattice (N*2)×Fin 4):=
  actualOccupiedPaperReadList (Paper.fineSite x.1)
    (actualDoubledMatterPath (actualSmoothPathRoute L p))

def actualSmoothMIDColumnPaths (L:ℕ)(Vf:Paper.GaugeField N)
    (cut:Paper.Lattice N)(a:ℝ):PathMatrix (Paper.Component N) (Paper.Component M) where
  Path _ _:=ActualSmoothPathChoice L
  finite _ _:=inferInstance
  coef x y p:=actualSmoothMIDColumnPathCoeff L Vf cut x y p
  weight _ _ p:=Real.exp (a*(actualSmoothPathRoute L p).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualSmoothFirstColumnPaths (L:ℕ)(Vf:Paper.GaugeField (N*2))
    (cut:Paper.Lattice N)(a:ℝ):PathMatrix (Paper.Component N) (Paper.Component M) where
  Path _ _:=ActualSmoothPathChoice L
  finite _ _:=inferInstance
  coef x y p:=actualSmoothFirstColumnPathCoeff L Vf cut x y p
  weight _ _ p:=Real.exp (a*(actualDoubledMatterPath (actualSmoothPathRoute L p)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

/-- Common real column and continued wave. Both upper/lower copies
multiply by e^{z/2}, no conjugation of complex z. -/
def actualSmoothWaveColumn (z:ℂ)(S:Matrix (Paper.Component N) (Paper.Component M) ℂ):
    Matrix (Paper.Component N) (Paper.Component M) ℂ:=
  Complex.exp (z/2) • S

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualDoubledMatterPath_length
