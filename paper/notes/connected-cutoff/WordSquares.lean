import WordMate

/-! # Sum of squares for the two possible last spins -/
namespace Paper.Occupied
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)
    (v : List ((Lattice N × Bool) × Fin 3))

theorem pairedReading_squares (hu : Regular U) (w : List (Component N))
    (q : (Lattice N × Bool) × Fin 3) :
    let A := pairedReading cut U v
    let z := w.map spinMate
    ‖A (word w * gen (colourLeft q)) * A (word z * gen (colourRight q)) -
      A (word w * gen (colourRight q)) * A (word z * gen (colourLeft q))‖ =
        ‖A (word w * gen (colourLeft q))‖^2 + ‖A (word w * gen (colourRight q))‖^2 := by
  intro A z
  obtain ⟨c,hc,hw⟩ := subst_mate_word w
  have hs (p : Component N) :
      star (A (word w * gen p)) =
      A ((c • word z) * subst (onSpin realForm) (gen p)) := by
    have h := pairedReading_conj cut U v hu (w ++ [p])
    rw [word_append,word_single,map_mul (subst (onSpin realForm)),hw] at h
    exact h
  have hsq (a : ℂ) : ((‖a‖^2 : ℝ) : ℂ) = a * star a := by
    rw [Complex.sq_norm,Complex.star_def,Complex.mul_conj]
  have hh : ‖c * colourChirality q‖ = 1 := by
    rw [norm_mul,hc,one_mul]
    unfold colourChirality
    split <;> simp
  have he : ((‖A (word w * gen (colourLeft q))‖^2 +
      ‖A (word w * gen (colourRight q))‖^2 : ℝ) : ℂ) =
      c * colourChirality q *
      (A (word w * gen (colourLeft q)) * A (word z * gen (colourRight q)) -
      A (word w * gen (colourRight q)) * A (word z * gen (colourLeft q))) := by
    rw [Complex.ofReal_add,hsq,hsq,hs,hs,subst_colourLeft,subst_colourRight,
      smul_mul_smul_comm,smul_mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  have h := congrArg norm he
  rw [norm_mul,hh,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
  exact h.symm

theorem pairedReading_append (p : (Lattice N × Bool) × Fin 3) (x : Grassmann N) :
    pairedReading cut U v (colourPair p * x) = pairedReading cut U (v++[p]) x := by
  simp only [pairedReading_eq,List.map_append,List.prod_append,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,mul_assoc]

theorem word_last_pair (w : List (Component N)) (q : (Lattice N × Bool) × Fin 3) :
    word w * gen (colourLeft q) * gen (colourRight q) = colourPair q * word w := by
  rw [mul_assoc]
  exact colourPair_commute _ _

theorem mate_extraction (f : Grassmann N →ₗ[ℂ] ℂ) (a b : List (Component N))
    (p : Component N) :
    ‖f (word (a ++ spinMate p :: b) * gen p)‖ =
      ‖f (colourPair (spinColour p) * word (a++b))‖ := by
  have hp : gen (spinMate p) * gen p = colourPair (spinColour p) ∨
      gen (spinMate p) * gen p = -colourPair (spinColour p) := by
    rcases spinColour_cases p with h|h
    · right
      conv_lhs => rw [h,spinMate_left,gen_swap]
      rfl
    · left
      conv_lhs => rw [h,spinMate_right]
      rfl
  rw [word_append,word_append]
  change ‖f (word a * (gen (spinMate p) * word b) * gen p)‖ = _
  rw [mul_assoc,mul_assoc,word_swap p b,mul_smul_comm,mul_smul_comm,map_smul,
    norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul,← mul_assoc (gen (spinMate p))]
  rcases hp with h|h <;>
    simp only [h,neg_mul,mul_neg,map_neg,norm_neg,← mul_assoc,colourPair_commute]

theorem mate_extraction_paired (a b : List (Component N)) (p : Component N) :
    ‖pairedReading cut U v (word ((a++p::b).map spinMate) * gen p)‖ =
      ‖pairedReading cut U (v++[spinColour p]) (word ((a++b).map spinMate))‖ := by
  rw [List.map_append,List.map_cons,List.map_append,mate_extraction,pairedReading_append]

end
end Paper.Occupied
