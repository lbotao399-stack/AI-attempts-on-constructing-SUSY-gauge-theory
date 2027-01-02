import QuaternionPair
import FiberExchange

/-! The signed two-pair difference is a sum of two norm squares.
The spectator may contain repeated or overlapping pairs. -/
namespace Paper.Occupied
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

/-- A component word fixed by the real form can serve as the common spectator. -/
theorem fiber_word_squares (hu : Regular U) (v : List (Component N))
    (hv : subst (onSpin realForm) (word v) = word v)
    (p q : (Lattice N × Bool) × Fin 3) :
    let A := fun u => fiber cut U (word v * u) / sigmaConstant N
    A (colourPair p) * A (colourPair q) - A 1 * A (colourPair p * colourPair q) =
      (if p.1.2 = q.1.2 then (1:ℂ) else -1) *
        ((‖A (gen (colourLeft p) * gen (colourLeft q))‖ ^ 2 +
          ‖A (gen (colourLeft p) * gen (colourRight q))‖ ^ 2 : ℝ) : ℂ) := by
  intro A
  have h (i j : Component N) :
      star (A (gen i * gen j)) =
        A (subst (onSpin realForm) (gen i) * subst (onSpin realForm) (gen j)) := by
    have e := fiber_word_conj cut U hu (v ++ [i,j])
    rw [word_append,show word [i,j] = gen i * gen j by simp [word],
      map_mul (subst (onSpin realForm)),hv,map_mul (subst (onSpin realForm))] at e
    exact e
  have hA (z : ℂ) (X : Grassmann N) : A (z • X) = z * A X := by
    unfold A
    rw [mul_smul_comm,map_smul,smul_eq_mul,mul_div_assoc]
  have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.sq_norm,Complex.star_def,Complex.mul_conj]
  have hp : A 1 * A (colourPair p * colourPair q) =
      A (colourPair p) * A (colourPair q) -
      A (gen (colourLeft p) * gen (colourLeft q)) * A (gen (colourRight p) * gen (colourRight q)) +
      A (gen (colourLeft p) * gen (colourRight q)) * A (gen (colourRight p) * gen (colourLeft q)) := by
    have e := fiber_plucker cut U v (colourLeft p) (colourRight p) (colourLeft q) (colourRight q)
    dsimp only at e
    rw [mul_assoc (gen (colourLeft p) * gen (colourRight p))] at e
    exact e
  rw [hp,Complex.ofReal_add,hsq,hsq,h,h,subst_colourLeft,subst_colourLeft,subst_colourRight,
    smul_mul_smul_comm,smul_mul_smul_comm,hA,hA,mul_neg,colourChirality_mul]
  split <;> ring

/-- Every common list of colour pairs meets the spectator condition automatically. -/
theorem fiber_pair_squares (hu : Regular U) (v : List ((Lattice N × Bool) × Fin 3))
    (p q : (Lattice N × Bool) × Fin 3) :
    let A := fun u => fiber cut U ((v.map colourPair).prod * u) / sigmaConstant N
    A (colourPair p) * A (colourPair q) - A 1 * A (colourPair p * colourPair q) =
      (if p.1.2 = q.1.2 then (1:ℂ) else -1) *
        ((‖A (gen (colourLeft p) * gen (colourLeft q))‖ ^ 2 +
          ‖A (gen (colourLeft p) * gen (colourRight q))‖ ^ 2 : ℝ) : ℂ) := by
  have hv : subst (onSpin realForm) (v.map colourPair).prod = (v.map colourPair).prod := by
    induction v with
    | nil => simp
    | cons r v ih => rw [List.map_cons,List.prod_cons,map_mul,subst_colourPair,ih]
  obtain ⟨l,hl⟩ := colourPair_prod_word v
  rw [hl] at hv ⊢
  exact fiber_word_squares cut U hu l hv p q

end
end Paper.Occupied
