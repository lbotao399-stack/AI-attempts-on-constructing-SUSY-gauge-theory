import SurfaceRepresentation

/-!
# Maximal graph conclusions on the same local algebra used in the gap implication
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

open Continuum (Tests Fields hookTests)

variable {S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {Λ : Type*} {F : Fields m t Λ}

open Compose (localPoly)
variable {X Y T U P : Ops D}

attribute [local instance] polynomialAdd

variable (C : CurrentSurfaces g F) (i j : Fin 2) (μ : Fin 4) (A B : localPoly F univ)

variable (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re) (cyc : F.HilbertCyclic)

structure ClosedSurfaceLaws (C : CurrentSurfaces g F) (q : Charges g F.grade) : Prop where
  first : ∀ i, readingGraph (polynomialStates F) (currentRead (C.row i)) =
    ((q.Q i).unbounded.closure.graph : Set (H × H))
  reflected : ∀ i, readingGraph (polynomialStates F) (currentRead (currentStar (C.row i))) =
    ((q.Q i).unbounded.closure.adjoint.graph : Set (H × H))
  real : ∀ z w, readingGraph (polynomialStates F) (realReading (surfaceReadings C) z w) =
    ((q.realOp z w).unbounded.closure.graph : Set (H × H))
  self : ∀ z w, IsSelfAdjoint (q.realOp z w).unbounded.closure
  domain : ∀ z w x, x ∈ (q.realOp z w).unbounded.closure.domain ↔
    x ∈ (chiralOp q z w).unbounded.closure.domain ∧
    x ∈ (chiralOp q z w).unbounded.closure.adjoint.domain
  vacuum : ∀ z w, ((s.Ω:H),0) ∈ (q.realOp z w).unbounded.closure.graph
  kernel : ∀ x, (x,0) ∈ (q.realOp 1 0).unbounded.closure.graph ∧
    (x,0) ∈ (q.realOp 0 1).unbounded.closure.graph ↔
    x ∈ Submodule.span ℂ ({(s.Ω:H)} : Set H)
  energy : ∀ x y, (x,y) ∈ s.G.graph ↔ ∃ u v : Fin 2 → H, diagonalProducts q x u v ∧
    (∑ i, (u i+v i)) = (4:ℂ) • y
  second : ∀ x, x ∈ s.G.domain ↔ ∀ i, ∃ u v : H,
    (x,u) ∈ (q.Q i).unbounded.closure.graph ∧
    (x,v) ∈ (q.Q i).unbounded.closure.adjoint.graph ∧
    finiteEnergyForm s u ∧ finiteEnergyForm s v
  mixed : ∀ i j x y z, chargeProduct (q.Q i) (q.Q j).dagger x y →
    chargeProduct (q.Q j).dagger (q.Q i) x z →
    (x,y+z) ∈ ((2:ℂ) • momentumOp g i j).unbounded.closure.graph
  variation : ∀ i (A : localPoly F univ), ∀ᶠ n in atTop,
    surfaceAction (reflectGrade F.grade) ((C.row i).op n) A.val =
    surfaceAction (reflectGrade F.grade) (q.Q i) A.val

theorem surface_laws : ClosedSurfaceLaws C (chargeOfSurface C pos cyc) where
  first := reading_Q (surfaceReadings C) (polynomial_graph F g pos cyc)
  reflected := reading_bar (surfaceReadings C) (polynomial_graph F g pos cyc)
  real := real_reading_graph (surfaceReadings C) (polynomial_graph F g pos cyc)
  self := real_self_adjoint _
  domain := polar_domain _
  vacuum := real_vacuum _
  kernel := charge_kernel _
  energy := hamiltonian_diagonal _
  second := second_charge_domain _
  mixed i j _ _ _ := closed_mixed _ i j
  variation i A := current_on_polynomial C i A pos cyc

#print axioms XuGap.EnergyUnits.surface_laws

end EnergyUnits
end XuGap
