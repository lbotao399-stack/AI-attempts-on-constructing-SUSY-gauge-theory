import SurfaceWard
import LocalBounds.Common

/-!
# Double local variations give the measured Gram entries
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

variable (J : LocalCurrent F) (A B : localPoly F univ)

variable (K : LocalCurrent F)

def currentBracket (J K : LocalCurrent F) (P : Ops D) : Prop :=
  zeroAction (AlgHom.id ℂ (Ops D))
    (fun n => J.op n * K.op n + K.op n * J.op n - P) (F.generators univ)

theorem current_double (h : currentBracket J K P) :
    currentValue J (currentPoly K B) + currentValue K (currentPoly J B) =
      gradedAction P false B.val := by
  have a := surface_double (R := Ops D) (σ := reflectGrade F.grade) (P := P)
    (T := J.op) (U := K.op) (E := F.generators univ)
    (reflect_twice F.grade) J.odd K.odd h (X := B.val) B.property
  have b := current_settles J (currentPoly K B)
  have c := current_settles K (currentPoly J B)
  obtain ⟨n,hn,hk,hb,hc,hj⟩ := (a.and ((current_settles K B).and
    (b.and (c.and (current_settles J B))))).exists
  rw [← hb,← hc]
  rw [hk,hj] at hn
  exact hn

theorem current_double_local (h : currentBracket J K P) :
    gradedAction P false B.val ∈ localPoly F univ := by
  rw [← current_double J B K h]
  exact (localPoly F univ).add_mem (currentPoly J (currentPoly K B)).property
    (currentPoly K (currentPoly J B)).property

theorem ground_momentum (g : Generators m) (μ : Fin 4) : (g.π μ).act s.Ω = 0 := by
  have h := (Compose.generator_band g le_rfl μ s.Ω (s.fix le_rfl)).2
  rw [zero_mul] at h
  exact norm_le_zero_iff.mp h

theorem current_gram (h : currentBracket J K P) (hv : P.act s.Ω = 0) :
    ⟪currentRead (currentStar J) A,currentRead K B⟫_ℂ +
      ⟪currentRead (currentStar K) A,currentRead J B⟫_ℂ =
      ⟪polynomialStates F A,P.act (polynomialStates F B)⟫_ℂ := by
  have a := flux_reverse (current_pair J) A (currentPoly K B)
  have b := flux_reverse (current_pair K) A (currentPoly J B)
  change ⟪currentRead (currentStar J) A,currentRead K B⟫_ℂ =
    ⟪polynomialStates F A,(currentValue J (currentPoly K B)).act s.Ω⟫_ℂ at a
  change ⟪currentRead (currentStar K) A,currentRead J B⟫_ℂ =
    ⟪polynomialStates F A,(currentValue K (currentPoly J B)).act s.Ω⟫_ℂ at b
  rw [a,b,← inner_add_right]
  change ⟪polynomialStates F A,
    (currentValue J (currentPoly K B) + currentValue K (currentPoly J B)).act s.Ω⟫_ℂ = _
  rw [current_double J B K h,gradedAction_even]
  change ⟪polynomialStates F A,
    P.act (polynomialStates F B) - B.val.act (P.act s.Ω)⟫_ℂ = _
  rw [hv,map_zero,sub_zero]

#print axioms XuGap.EnergyUnits.current_double
#print axioms XuGap.EnergyUnits.current_double_local
#print axioms XuGap.EnergyUnits.ground_momentum
#print axioms XuGap.EnergyUnits.current_gram

end EnergyUnits
end XuGap
