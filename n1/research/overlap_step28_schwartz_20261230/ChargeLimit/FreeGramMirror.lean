import ChargeLimit.FreeGramMate

/-! The reflected insertion is itself a single γ(F)λ component. No assumption about positivity of a finite-cutoff functional is involved. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

lemma row_move (d : Cube.Pair) (α β : Fin 4) :
    ∑ t, gamma 1 β t * star (blade d α t) =
      clock d * clock d * (blade d (mate α) β * parity α) := by
  have h := congrArg (fun B : Mat => B β α) (blade_move d)
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.transpose_apply] at h
  rw [h]
  simp [mate_entry]

lemma reflection_entry (d : Cube.Pair) (α β : Fin 4) :
    conjugation (label (d,α)) (label (d,β)) = gamma 1 β α := by
  rw [← axis_charge,Matrix.neg_apply]
  simp [label,conjugation]

theorem mirror_unit (α : Fin 4) (a : Cube.Input) :
    mirrorRow (unitSpin α) a = parity α * word (unitSpin (mate α)) a := by
  obtain ⟨d,β⟩ := a
  calc
    _ = star (clock d) * 2 / clock d *
        ∑ t, gamma 1 β t * star (blade d α t) := by
      rw [mirrorRow,Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [vector,word_unit,reflection_entry,star_mul,star_mul,star_ofNat]
      ring
    _ = _ := by
      rw [row_move,word_unit,clock_star]
      have hn := clock_ne d
      dsimp only
      field_simp

end ChargeLimit.FreeGram
