import SurfaceRepresentation

/-!
# Identifying the continuum algebra by weak elementary smear variations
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

variable (Z : Superalgebra D)

def surfaceMatches : Prop :=
  ∀ i X, X ∈ F.generators univ → ∀ A B : localPoly F univ,
    Tendsto (fun n => ⟪polynomialStates F A,
      (surfaceAction (reflectGrade F.grade) ((C.row i).op n) X).act (polynomialStates F B)⟫_ℂ)
      atTop (𝓝 ⟪polynomialStates F A,
      (surfaceAction (reflectGrade F.grade) (algebraOp Z i) X).act (polynomialStates F B)⟫_ℂ)

theorem surface_matches_self :
    surfaceMatches C (chargeOfSurface C pos cyc).physical := by
  intro i X hX A B
  let U : localPoly F univ := ⟨X,Algebra.subset_adjoin hX⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [current_on_polynomial C i U pos cyc] with n hn
  change surfaceAction _ _ X = surfaceAction _ _ X at hn
  rw [hn]
  rfl

theorem surface_on_letter (h : surfaceMatches C Z) (X : Ops D) (a : X ∈ F.generators univ) :
    surfaceAction (reflectGrade F.grade) ((chargeOfSurface C pos cyc).Q i) X =
    surfaceAction (reflectGrade F.grade) (algebraOp Z i) X := by
  apply ops_word (polynomial_graph F g pos cyc)
  intro A B
  exact tendsto_nhds_unique (surface_matches_self C pos cyc i X a A B) (h i X a A B)

theorem surface_on_algebra (h : surfaceMatches C Z) (X : Ops D) (a : X ∈ localPoly F univ) :
    surfaceAction (reflectGrade F.grade) ((chargeOfSurface C pos cyc).Q i) X =
    surfaceAction (reflectGrade F.grade) (algebraOp Z i) X := by
  unfold localPoly at a
  induction a using Algebra.adjoin_induction with
  | mem Y hY => exact surface_on_letter C i pos cyc Z h Y hY
  | algebraMap z => rw [surface_scalar,surface_scalar]
  | add Y U _ _ a b => rw [map_add,map_add,a,b]
  | mul Y U _ _ a b => rw [surface_product,surface_product,a,b]

theorem surface_vacuum (e : Grading s) (T X : Ops D) (h : T.act s.Ω = 0) :
    (surfaceAction (reflectGrade e) T X).act s.Ω = T.act (X.act s.Ω) := by
  change T.act (X.act s.Ω) - (reflectGrade e X).act (T.act s.Ω) = _
  rw [h,map_zero,sub_zero]

theorem surface_identifies (v : ∀ i, Z.Q i s.Ω = 0) (h : surfaceMatches C Z) :
    (chargeOfSurface C pos cyc).physical = Z := by
  apply superalgebra_from_Q
  funext i
  suffices k : (chargeOfSurface C pos cyc).Q i = algebraOp Z i from congrArg Ops.act k
  apply ops_word (polynomial_graph F g pos cyc)
  intro A B
  have b := surface_on_algebra C i pos cyc Z h B.val B.property
  have k := congrArg (fun T : Ops D => T.act s.Ω) b
  dsimp only at k
  rw [surface_vacuum _ _ _ ((chargeOfSurface C pos cyc).vacuum i).1,
    surface_vacuum _ (algebraOp Z i) _ (v i)] at k
  exact congrArg (fun x : D => ⟪polynomialStates F A,x⟫_ℂ) k

#print axioms XuGap.EnergyUnits.surface_matches_self
#print axioms XuGap.EnergyUnits.surface_on_letter
#print axioms XuGap.EnergyUnits.surface_on_algebra
#print axioms XuGap.EnergyUnits.surface_vacuum
#print axioms XuGap.EnergyUnits.surface_identifies

end EnergyUnits
end XuGap
