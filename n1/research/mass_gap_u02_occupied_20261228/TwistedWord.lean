import XuGap.ContactShear
import XuGap.SourcePhase
import XuGap.AuxiliaryWords

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Multiplication on left-source coefficients

Right contraction by a single row removes a field. A left-source
pair acts by the two right contractions in product order. The phase
−i on each remaining field reverses the elementary contact shift.
-/

variable {I : Type} [Fintype I] {k : ℕ}

def twisted (P : Bra I) : Acting I := tilt.comp (sourceAction P)
def times (P : Bra I) (W : Ket I) : Ket I := W.comp (sourceAction P)

theorem times_mul (P Q : Bra I) (W : Ket I) :
    times Q (times P W) = times (P*Q) W := by
  rw [times,times,times,map_mul]
  rfl

theorem times_one (W : Ket I) : times 1 W = W := by rw [times,map_one]; rfl

variable {P : Bra I} {K : Matrix I I ℂ} (h : Shear P (fun f => -(f ᵥ* K)))
include h

theorem twisted_raw (f : Test I) (a : Bra I) :
    twisted P (raw f a) = (-Complex.I) • centered K f (twisted P a) := by
  rw [twisted,LinearMap.comp_apply,h.field,map_add,tilt_raw,tilt_remove,
    map_neg,LinearMap.neg_apply,LinearMap.comp_apply,centered_apply,smul_add]
  simp only [neg_smul,smul_neg]

theorem twisted_visit (l : List (Test I)) :
    twisted P (visit 0 l 1) = ((-Complex.I)^l.length) • visit K l 1 := by
  induction l using List.reverseRecOn with
  | nil =>
    change tilt (sourceAction P 1) = ((-Complex.I)^0) • (1 : Bra I)
    rw [h.empty,tilt_empty,pow_zero,one_smul]
  | append_singleton l f ih =>
    rw [visit_last,visit_last,centered_zero,twisted_raw h,ih,map_smul,smul_smul,
      List.length_append,List.length_singleton,pow_succ']

theorem left_shift (W : Ket I) (f : Fin k → Test I) :
    times P (W.comp tilt) (blade f) =
      (-Complex.I)^k * W (visit K (List.ofFn f) 1) := by
  change W (twisted P (blade f)) = _
  rw [← visit_blade,twisted_visit h,List.length_ofFn,map_smul,smul_eq_mul]

#print axioms XuGap.OriginalMeasure.Occupied.times_mul
#print axioms XuGap.OriginalMeasure.Occupied.times_one
#print axioms XuGap.OriginalMeasure.Occupied.twisted_raw
#print axioms XuGap.OriginalMeasure.Occupied.twisted_visit
#print axioms XuGap.OriginalMeasure.Occupied.left_shift

end XuGap.OriginalMeasure.Occupied
