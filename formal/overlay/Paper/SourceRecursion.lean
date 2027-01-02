import Paper.Step24
import Paper.Physical
import Paper.PairSource

/-! # Recovering a Grassmann functional from integration by parts

The top coefficient fixes the normalization even when the vacuum vanishes.
The right derivative determines the sign in the transformed recursion. -/

namespace Paper.Occupied
open Matrix
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]

/-- A linear functional killing every right derivative is fixed by one
value, on the product of all generators in the target order. -/
theorem integral_unique (f : Grass n →ₗ[ℂ] ℂ) (h : ∀ i A, f (deriv i A) = 0)
    (A : Grass n) : f A = f top * berezinOn A := by
  have w (l : List n) : f (word l) = f top * berezinOn (word l) := by
    by_cases e : ∀ i, i ∈ l
    · have t : (List.ofFn (Fintype.equivFin n).symm).Nodup :=
        List.nodup_ofFn.mpr (Fintype.equivFin n).symm.injective
      obtain ⟨y,r⟩ := word_of_killed (x:=word l) t (fun i _ => word_kill (e i))
      change word l = y * top at r
      rw [r,kill_top,map_smul,map_smul,berezin_top,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]
    obtain ⟨i,hi⟩ := not_forall.mp e
    have t := deriv_word hi 1
    rw [one_mul,deriv_one,zero_mul,smul_zero] at t
    have q : deriv i (word l * gen i) = word l := by
      rw [deriv_gen,if_pos rfl,t,zero_mul,sub_zero]
    rw [← q,h,berezin_deriv,mul_zero]
  have k : ∀ l : List n, f (A * word l) = f top * berezinOn (A * word l) := by
    induction A using grass_induction with
    | one => intro l; rw [one_mul,w]
    | add x y a b => intro l; rw [add_mul,map_add,map_add,a,b,mul_add]
    | smul c x a => intro l; rw [smul_mul_assoc,map_smul,map_smul,a,smul_eq_mul,smul_eq_mul,mul_left_comm]
    | mul x i a =>
      intro l
      rw [mul_assoc,show gen i * word l = word (i::l) by simp [word]]
      exact a _
  simpa [word] using k []

theorem slope_skew (M : Matrix n n ℂ) (s : Mᵀ = -M) (i : n) :
    slopeForm (-M) i = ∑ j, M i j • gen j := by
  rw [slopeForm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have t : M j i = - M i j := congrFun (congrFun s i) j
  rw [smul_smul,Matrix.neg_apply,Matrix.neg_apply,t]
  congr 1
  ring

theorem gaussian_top (M : Matrix n n ℂ) : gaussianOn M * top = top := by
  have t : body (gaussianOn M) = 1 := by
    rw [gaussianOn,Finset.sum_range_succ']
    simp [form_body]
  rw [kill_top,show ExteriorAlgebra.algebraMapInv (gaussianOn M) = 1 from t,one_smul]

/-- Right integration by parts determines every ordered coefficient
without assuming that the skew matrix is invertible. -/
theorem source_recursion (M : Matrix n n ℂ) (s : Mᵀ = -M)
    (f : Grass n →ₗ[ℂ] ℂ)
    (h : ∀ i A, f (deriv i A) = f (A * ∑ j, M i j • gen j))
    (A : Grass n) : f A = f top * berezinOn (gaussianOn M * A) := by
  let g := f.comp (LinearMap.mul ℂ (Grass n) (gaussianOn (-M)))
  have t (i : n) (B : Grass n) : g (deriv i B) = 0 := by
    have a := h i (gaussianOn (-M) * B)
    have e : (∑ j, M i j • (gen j : Grass n)) * subst (-1 : Matrix n n ℂ) B =
        B * ∑ j, M i j • gen j := by
      rw [Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc,mul_smul_comm,swap_involute]
    rw [deriv_mul,deriv_gaussian,slope_skew _ s,mul_assoc (gaussianOn (-M)),e,
      map_add,← mul_assoc (gaussianOn (-M))] at a
    exact add_eq_right.mp a
  have r := integral_unique g t (gaussianOn M * A)
  change f (gaussianOn (-M) * (gaussianOn M * A)) =
    f (gaussianOn (-M) * top) * _ at r
  rwa [← mul_assoc,← Berezin.gaussian_add,neg_add_cancel,PairFlip.empty,one_mul,
    gaussian_top] at r

section
variable {k : Type} [Fintype k] [DecidableEq k]

/-- The rows of the inverse substitution give the transformed right derivatives. -/
theorem derivative_change (R : Matrix n k ℂ) (S : Matrix k n ℂ) (e : R * S = 1)
    (A : Grass n) (i : n) :
    subst R (deriv i A) = ∑ j, S j i • deriv j (subst R A) := by
  induction A using grass_induction with
  | one => simp [deriv_one]
  | add x y a b => simp only [map_add,a,b,smul_add,Finset.sum_add_distrib]
  | smul c x a =>
    simp only [map_smul,a,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  | mul x p a =>
    rw [deriv_gen,map_sub,map_mul,map_mul,a,subst_gen,Finset.sum_mul]
    have h (j : k) : deriv j (subst R x * ∑ l, R p l • gen l) =
        R p j • subst R x - deriv j (subst R x) * ∑ l, R p l • gen l := by
      simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,deriv_gen,smul_sub,
        Finset.sum_sub_distrib]
      simp
    simp_rw [h,smul_sub,Finset.sum_sub_distrib,← smul_mul_assoc]
    congr 1
    rw [show (∑ j, S j i • (R p j • subst R x)) =
        (R * S) p i • subst R x from by
          rw [Matrix.mul_apply,Finset.sum_smul]
          exact Finset.sum_congr rfl fun j _ => by rw [smul_smul,mul_comm],e,Matrix.one_apply]
    by_cases d : i = p
    · subst d; simp
    simp [d,Ne.symm d]

theorem source_change (R : Matrix n k ℂ) (S : Matrix k n ℂ)
    (e : R * S = 1) (M : Matrix n n ℂ) (T : Matrix k k ℂ) (m : Sᵀ * T = M * R)
    (f : Grass k →ₗ[ℂ] ℂ)
    (h : ∀ j A, f (deriv j A) = f (A * ∑ l, T j l • gen l))
    (i : n) (A : Grass n) :
    f (subst R (deriv i A)) = f (subst R (A * ∑ j, M i j • gen j)) := by
  rw [derivative_change R S e,map_sum,map_mul,map_sum]
  simp_rw [map_smul,h,subst_gen]
  have u : (∑ j, S j i • (∑ l, T j l • (gen l : Grass k))) =
      ∑ j, M i j • (∑ l, R j l • (gen l : Grass k)) := by
    simp_rw [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=n))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul,← Finset.sum_smul]
    exact congrArg (fun a : ℂ => a • gen l) (congrFun (congrFun m i) l)
  rw [← u,Finset.mul_sum,map_sum]
  simp_rw [mul_smul_comm,map_smul]
end
end
end Paper.Occupied
