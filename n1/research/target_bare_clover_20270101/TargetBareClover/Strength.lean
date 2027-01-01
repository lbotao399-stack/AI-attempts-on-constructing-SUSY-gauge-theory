import TargetBareClover.Clover
import TargetFree.SpinPairs

/-! Strength times the central gluino at the same colour. No normalization or division by an expectation is used. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open TargetFree

def evaluate (U : Links) : Bare →ₐ[ℂ] Gluinos :=
  (Pi.evalAlgHom ℂ (fun _ : Links => Gluinos) U).comp Bare.val

theorem read_letter (U : Links) (i : Fin 4) (a : Fin 3) :
    evaluate U (letter i a) = bareGluino (0,i,a) := rfl

def rooted (i j α : Fin 4) (s t : Bool) : Bare :=
  ∑ a, faceScalar i j s t a * letter α a

def strength (i j α : Fin 4) : Bare :=
  ∑ a : Fin 3, (⟨fun U => algebraMap ℂ Gluinos (clover U i j a),
    clover_poly i j a⟩ : Bare) * letter α a

theorem read_rooted (U : Links) (i j α : Fin 4) (s t : Bool) :
    evaluate U (rooted i j α s t) =
      ∑ a, signal a (face U i j s t) • bareGluino (0,α,a) := by
  simp only [rooted,map_sum,map_mul,read_letter,Algebra.smul_def]
  rfl

theorem read_strength (U : Links) (i j α : Fin 4) :
    evaluate U (strength i j α) = ∑ a, clover U i j a • bareGluino (0,α,a) := by
  simp only [strength,map_sum,map_mul,read_letter,Algebra.smul_def]
  rfl

theorem ext_read {x y : Bare} (h : ∀ U, evaluate U x = evaluate U y) :
    x = y := Subtype.ext (funext h)

theorem strength_swap (i j α : Fin 4) :
    strength j i α = -strength i j α := by
  apply ext_read
  intro U
  simp only [map_neg,read_strength,clover_swap U i j,neg_smul,Finset.sum_neg_distrib]

theorem strength_average (i j α : Fin 4) :
    strength i j α =
      ∑ s, ∑ t, (sign s * sign t / 4) • rooted i j α s t := by
  apply ext_read
  intro U
  simp only [map_sum,map_smul,read_strength,read_rooted,Finset.smul_sum,smul_smul]
  simp only [Fintype.sum_bool,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [clover,sign,Bool.false_eq_true,↓reduceIte]
  module

end
end TargetBareClover

#print axioms TargetBareClover.evaluate
#print axioms TargetBareClover.read_letter
#print axioms TargetBareClover.rooted
#print axioms TargetBareClover.strength
#print axioms TargetBareClover.read_rooted
#print axioms TargetBareClover.read_strength
#print axioms TargetBareClover.ext_read
#print axioms TargetBareClover.strength_swap
#print axioms TargetBareClover.strength_average
