import SurfaceFrame
import FluxGraphs

/-!
# The elementary local surface laws supply all smooth charge hypotheses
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

theorem current_involution (J : LocalCurrent F) : currentStar (currentStar J) = J := by
  have r : (currentStar (currentStar J)).op = J.op :=
    funext fun n => Ops.involution _
  suffices h : ∀ K : LocalCurrent F, K.op = J.op → K = J from h _ r
  intro K k
  cases J
  cases K
  congr

theorem momentum_zero (g : Generators m) (i j : Fin 2) :
    ((2 : ℂ) • momentumOp g i j).act s.Ω = 0 := by
  change (2 : ℂ) • (momentumOp g i j).act s.Ω = 0
  rw [momentum_act]
  unfold bispinor
  split_ifs <;> simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    ground_momentum,smul_zero,add_zero,sub_zero]

theorem surface_translates :
    ⟪currentRead (C.row i) A,((g.π μ).act (polynomialStates F B):H)⟫_ℂ =
    ⟪((g.π μ).act (polynomialStates F A):H),currentRead (currentStar (C.row i)) B⟫_ℂ := by
  rw [← generator_state C μ A,← current_pair (C.row i)]
  change ⟪(currentValue (C.row i) A).act s.Ω,(g.π μ).act (polynomialStates F B)⟫_ℂ =
    ⟪(currentValue (C.row i) (generatorPoly C μ A)).act s.Ω,polynomialStates F B⟫_ℂ
  rw [generator_current,commutator_ground _ (ground_momentum g μ),(g.π μ).pair,g.hermitian]

def surfaceReadings : FluxReadings g F.grade (polynomialStates F) where
  Q i := currentRead (C.row i)
  bar i := currentRead (currentStar (C.row i))
  pair i := current_pair _
  odd i := current_odd _
  translate μ i := surface_translates C i μ
  same i j A B := by
    have h := current_gram (C.row i) A B (C.row j) (C.same i j) rfl
    change _ = ⟪polynomialStates F A,(0:D)⟫_ℂ at h
    rwa [inner_zero_right] at h
  mixed i j A B := by
    have h := current_gram (C.row i) A B (currentStar (C.row j)) (C.mixed i j)
      (momentum_zero g i j)
    rw [current_involution] at h
    rw [← momentum_act g i j]
    exact h

def chargeOfSurface (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (cyc : F.HilbertCyclic) : Charges g F.grade :=
  wordCharges (surfaceReadings C) (polynomial_graph F g pos cyc)

#print axioms XuGap.EnergyUnits.current_involution
#print axioms XuGap.EnergyUnits.momentum_zero
#print axioms XuGap.EnergyUnits.surface_translates

end EnergyUnits
end XuGap
