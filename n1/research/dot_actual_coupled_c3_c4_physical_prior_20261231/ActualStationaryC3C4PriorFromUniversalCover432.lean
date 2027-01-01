import ActualStationaryC3C4CoupledLaurentTensor432
import ActualOrdinaryClassicalChildRecord432

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {M:ℕ+}

/-- Actual universal PRE-LAURENT anchored link coefficient,
the complete signed physical source of the stationary residual.
Convert its singleton numbered link axes to exterior factors.
Finite mesh coefficients may NOT be substituted for this
universal cover coefficient. -/
def actualStationaryC3UniversalLinkTensor432
    (K:(Fin 2→Fin 4→ℤ)→(Fin 3→Fin 4)→(Fin 3→Fin 3)→ℝ)
    (c:Fin 3→Fin 3):ActualStationaryTensorExterior432 2:=
  fun n S=>∑ a:Fin 3→Fin 4,
    if ∀j,S j={a j} then K (fun i μ=>n (i,μ)) a c else 0

def actualStationaryC4UniversalLinkTensor432
    (K:(Fin 3→Fin 4→ℤ)→(Fin 4→Fin 4)→(Fin 4→Fin 3)→ℝ)
    (c:Fin 4→Fin 3):ActualStationaryTensorExterior432 3:=
  fun n S=>∑ a:Fin 4→Fin 4,
    if ∀j,S j={a j} then K (fun i μ=>n (i,μ)) a c else 0

/-- Actual coupled n=3 exterior lift evaluated on every
numbered positive oriented face. Color is passive: no finite
color averaging substitute. -/
def actualStationaryC3LiftedCover432
    (K:(Fin 2→Fin 4→ℤ)→(Fin 3→Fin 4)→(Fin 3→Fin 3)→ℝ)
    (z:Fin 2→Fin 4→ℤ)(p:Fin 3→ActualStationaryPlane)(c:Fin 3→Fin 3):ℝ:=
  actualStationaryC3CoupledLaurentLift432 (actualStationaryC3UniversalLinkTensor432 K c)
    (fun r=>z r.1 r.2) (fun j=>{(p j).val.1,(p j).val.2})

def actualStationaryC4LiftedCover432
    (K:(Fin 3→Fin 4→ℤ)→(Fin 4→Fin 4)→(Fin 4→Fin 3)→ℝ)
    (z:Fin 3→Fin 4→ℤ)(p:Fin 4→ActualStationaryPlane)(c:Fin 4→Fin 3):ℝ:=
  actualStationaryC4CoupledLaurentLift432 (actualStationaryC4UniversalLinkTensor432 K c)
    (fun r=>z r.1 r.2) (fun j=>{(p j).val.1,(p j).val.2})

/-- The actual next complete prior path bank from the actual
universal stationary link residual, canonical original lift,
real invariant color coefficient basis and full nonlinear H
record conversion. These explicit definitions do not prove
actual K generation, closure, absolute convergence, symmetry
projection, or equality to the finite mesh by themselves. -/
def actualStationaryC3PriorFromCover432
    (K:(Fin 2→Fin 4→ℤ)→(Fin 3→Fin 4)→(Fin 3→Fin 3)→ℝ):
    ActualClassicalC3CoverKey432 M×ActualStationaryHChannel→
      ActualOrdinaryClassicalC3Record M:=
  actualClassicalC3NextPrior432 (actualStationaryC3LiftedCover432 K)

def actualStationaryC4PriorFromCover432
    (K:(Fin 3→Fin 4→ℤ)→(Fin 4→Fin 4)→(Fin 4→Fin 3)→ℝ):
    ActualClassicalC4CoverKey432 M×ActualStationaryHChannel→
      ActualOrdinaryClassicalC4Record M:=
  actualClassicalC4NextPrior432 (actualStationaryC4LiftedCover432 K)

end Step17Source.Occupied.Marked
