import Raw
import Paper.Duality

/-!
# Operator norms of ordered raw sources

The only constant per insertion is the square root of two. The estimate
is independent of the number of sites and of the occupied rank.
-/

set_option autoImplicit false
noncomputable section
namespace Paper.Occupied
open YM.CF YM.CF.Fock Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance] opCStarAlgebra

variable {n : Type*} [LinearOrder n] [Fintype n] {J : Op n}

/-- The two mixed CAR terms each give the identity. -/
theorem raw_car (hu : J ∈ unitary (Op n)) (i : n) :
    let A := raw J (Pi.single i 1)
    star A * A + A * star A = 1 + 1 := by
  let x := acts J (basisKet i)
  let y := basisKet i
  have h : raw J (Pi.single i 1) = create x - remove y := by
    rw [raw_apply,show creators (J *ᵥ Pi.single i 1) = create x by
      rw [create_def]
      change (∑ j, (J *ᵥ Pi.single i 1) j • put j) = _
      simp [x]]
    rw [show remove y = takeF i from remove_take i]
    change _ - (∑ j, (Pi.single i (1 : ℂ) : n → ℂ) j • takeF j) = _
    simp [Pi.single_apply,ite_smul]
  have hy : inner ℂ y y = 1 := by simp [y]
  have hx : inner ℂ x x = 1 := (act_unit_inner ⟨J,hu⟩ y y).trans hy
  have ha : remove x * remove y + remove y * remove x = 0 := by
    unfold remove
    rw [← star_mul,← star_mul,← star_add,car_create,star_zero]
  have hb := car x x
  have hc := car y y
  rw [hx,one_smul] at hb
  rw [hy,one_smul] at hc
  dsimp only
  rw [h,star_sub,show star (remove y) = create y from star_star _]
  change (remove x - create y) * (create x - remove y) +
    (create x - remove y) * (remove x - create y) = _
  calc
    _ = (remove x * create x + create x * remove x) +
        (remove y * create y + create y * remove y) -
        (remove x * remove y + remove y * remove x) -
        (create x * create y + create y * create x) := by
          simp only [sub_mul,mul_sub]
          abel
    _ = _ := by rw [hb,hc,ha,car_create,sub_zero,sub_zero]

/-- Nilpotence makes the single-insertion bound exact. -/
theorem raw_single_norm (hs : Jᵀ = -J) (hu : J ∈ unitary (Op n)) (i : n) :
    ‖raw J (Pi.single i 1)‖ = Real.sqrt 2 := by
  let A := raw J (Pi.single i 1)
  have hcar : star A * A + A * star A = 1 + 1 := raw_car hu i
  have hn : A ≠ 0 := by
    intro h
    rw [h,zero_mul,mul_zero,zero_add] at hcar
    have z := congrArg (fun B : FC n => B ∅ ∅) hcar
    norm_num at z
  have hsq : A * A = 0 := raw_sq hs _
  have hc : A * (star A * A) = A + A := by
    have e := congrArg (fun B => A * B) hcar
    rw [mul_add,mul_add,← mul_assoc A A,hsq,zero_mul,add_zero,mul_one] at e
    exact e
  have hd : (star A * A) * (star A * A) = (2 : ℝ) • (star A * A) := by
    rw [mul_assoc (star A) A,hc,mul_add,two_smul]
  have he : ‖star A * A‖ * ‖star A * A‖ = 2 * ‖star A * A‖ := by
    rw [← CStarRing.norm_star_mul_self,star_mul,star_star,hd,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hn' : ‖star A * A‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((CStarRing.star_mul_self_ne_zero_iff A).mpr hn)
  have hf : ‖star A * A‖ = 2 := mul_right_cancel₀ hn' he
  rw [CStarRing.norm_star_mul_self] at hf
  change ‖A‖ = Real.sqrt 2
  rw [← hf,Real.sqrt_mul_self (norm_nonneg A)]

/-- Repetitions and arbitrary ordering are allowed. -/
theorem raw_word_bound (hs : Jᵀ = -J) (hu : J ∈ unitary (Op n)) (l : List n) :
    ‖rawSource J hs (word l)‖ ≤ Real.sqrt 2 ^ l.length := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    rw [show word (i :: l) = gen i * word l from rfl,map_mul,gen,raw_vector,
      List.length_cons,pow_succ']
    refine (norm_mul_le ..).trans ?_
    rw [raw_single_norm hs hu i]
    exact mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)

end Paper.Occupied
