import ChargeLimit.WhitneyShifts

/-! Move a coarse translation across the polarized deficit without
moving through any choice of a minimizing link representative. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

lemma invariant_diag (A : Edges N) (i : Fin 4) :
    remainder (slide A (unitStep i)) (slide A (unitStep i)) = remainder A A := by
  rw [rem_diag,rem_diag,slide_energy,shift_schur]

lemma diagonal (A B : Edges N) :
    remainder (A-B) (A-B) = remainder A A + remainder B B - 2 * remainder A B := by
  rw [rem_sub,symmetric A (A-B),symmetric B (A-B),rem_sub,rem_sub,symmetric B A]
  ring

theorem invariant (A B : Edges N) (i : Fin 4) :
    remainder (slide A (unitStep i)) (slide B (unitStep i)) = remainder A B := by
  have he := invariant_diag (A-B) i
  rw [slide_sub,diagonal,diagonal,invariant_diag,invariant_diag] at he
  linarith only [he]

lemma across (A B : Edges N) (i : Fin 4) :
    remainder (slide A (unitStep i)) B = remainder A (slide B (-unitStep i)) := by
  have he := invariant A (slide B (-unitStep i)) i
  rwa [slide_cancel] at he

lemma opposite (A B : Edges N) (i : Fin 4) :
    remainder (slide A (-unitStep i)) B = remainder A (slide B (unitStep i)) := by
  rw [symmetric,← across,symmetric]

def kernel (N : ℕ+) : Edges N →ₗ[ℝ] Module.Dual ℝ (Edges N) where
  toFun A := {
    toFun B := remainder A B
    map_add' := by
      intro B D
      rw [symmetric,rem_add,symmetric B,symmetric D]
    map_smul' := by
      intro t B
      rw [symmetric,rem_scale,symmetric B]
      rfl
  }
  map_add' := by intro A B; ext H; exact rem_add _ _ _
  map_smul' := by intro r A; ext H; exact rem_scale _ _ _

end ChargeLimit.Whitney
