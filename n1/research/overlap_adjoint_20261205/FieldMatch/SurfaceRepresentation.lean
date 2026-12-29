import SurfaceBridge
import FluxRealGraphs

/-!
# The reconstructed charge implements every stabilized variation on the entire smooth domain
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

theorem surface_result :
    ((chargeOfSurface C pos cyc).Q i).act (polynomialStates F A) =
      (currentValue (C.row i) A).act s.Ω :=
  Subtype.ext (measured_action (surfaceReadings C) (polynomial_graph F g pos cyc) i A)

theorem surface_result_star :
    ((chargeOfSurface C pos cyc).Q i).dagger.act (polynomialStates F A) =
      (currentValue (currentStar (C.row i)) A).act s.Ω :=
  Subtype.ext (measured_reflection (surfaceReadings C) (polynomial_graph F g pos cyc) i A)

theorem current_product (J : LocalCurrent F) :
    currentValue J (A*B) =
      currentValue J A * B.val + reflectGrade F.grade A.val * currentValue J B := by
  obtain ⟨n,h,a,b⟩ := ((current_settles J (A*B)).and
    ((current_settles J A).and (current_settles J B))).exists
  rw [← h,← a,← b]
  exact surface_product _ _ A.val B.val

include g pos cyc in
theorem current_implements (J : LocalCurrent F) (T : Ops D)
    (h : ∀ A : localPoly F univ, T.act (polynomialStates F A) =
      (currentValue J A).act s.Ω) :
    surfaceAction (reflectGrade F.grade) T A.val = currentValue J A := by
  apply ops_word (polynomial_graph F g pos cyc)
  intro X Y
  rw [surface_apply]
  change ⟪polynomialStates F X,T.act (polynomialStates F (A*Y)) -
    (reflectGrade F.grade A.val).act (T.act (polynomialStates F Y))⟫_ℂ = _
  rw [h,h,current_product]
  change ⟪polynomialStates F X,(currentValue J A).act (polynomialStates F Y) +
    (reflectGrade F.grade A.val).act ((currentValue J Y).act s.Ω) -
    (reflectGrade F.grade A.val).act ((currentValue J Y).act s.Ω)⟫_ℂ = _
  rw [add_sub_cancel_right]

theorem current_on_polynomial :
    ∀ᶠ n in atTop, surfaceAction (reflectGrade F.grade) ((C.row i).op n) A.val =
      surfaceAction (reflectGrade F.grade) ((chargeOfSurface C pos cyc).Q i) A.val := by
  rw [current_implements (g := g) A pos cyc (C.row i) _
    (fun B => surface_result C i B pos cyc)]
  exact current_settles _ _

theorem reflected_on_polynomial :
    ∀ᶠ n in atTop, surfaceAction (reflectGrade F.grade) ((C.row i).op n).dagger A.val =
      surfaceAction (reflectGrade F.grade) ((chargeOfSurface C pos cyc).Q i).dagger A.val := by
  rw [current_implements (g := g) A pos cyc (currentStar (C.row i)) _
    (fun B => surface_result_star C i B pos cyc)]
  exact current_settles (currentStar (C.row i)) _

#print axioms XuGap.EnergyUnits.surface_result
#print axioms XuGap.EnergyUnits.surface_result_star
#print axioms XuGap.EnergyUnits.current_product
#print axioms XuGap.EnergyUnits.current_implements
#print axioms XuGap.EnergyUnits.current_on_polynomial
#print axioms XuGap.EnergyUnits.reflected_on_polynomial

end EnergyUnits
end XuGap
