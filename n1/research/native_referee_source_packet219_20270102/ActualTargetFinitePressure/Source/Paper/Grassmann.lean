import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! # Grassmann integrals

Substitutions in the Grassmann algebra over a finite index type, the Berezin integral, and Gaussian elements. -/
namespace Paper
open Matrix
noncomputable section
variable {n m l : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]

/-- The Grassmann algebra with one generator for each element of `n`. -/
abbrev Grass (n : Type*) := ExteriorAlgebra ℂ (n → ℂ)
/-- The generator that belongs to `p`. -/
def gen (p : n) : Grass n := ExteriorAlgebra.ι ℂ (Pi.single p 1)
/-- The substitution `θ_p ↦ ∑ q, R p q θ_q`. -/
def subst (R : Matrix n m ℂ) : Grass n →ₐ[ℂ] Grass m := ExteriorAlgebra.map (toLin' Rᵀ)
/-- The Berezin integral over all generators. -/
def berezinOn : Grass n →ₗ[ℂ] ℂ :=
  ExteriorAlgebra.liftAlternating fun k => if h : Fintype.card n = k then
    (Pi.basisFun ℂ n).det.domDomCongr ((Fintype.equivFin n).trans (finCongr h)) else 0
/-- The quadratic element `½ θᵀ M θ`. -/
def form (M : Matrix n n ℂ) : Grass n := (1/2 : ℂ) • ∑ p, ∑ q, M p q • (gen p * gen q)
/-- `exp (½ θᵀ M θ)`. -/
def gaussianOn (M : Matrix n n ℂ) : Grass n :=
  ∑ k ∈ Finset.range (Fintype.card n + 1), (k.factorial : ℂ)⁻¹ • form M ^ k

lemma subst_gen (R : Matrix n m ℂ) (p : n) : subst R (gen p) = ∑ q, R p q • gen q := by
  unfold subst gen
  rw [ExteriorAlgebra.map_apply_ι]
  have h : toLin' Rᵀ (Pi.single p 1) = ∑ q, R p q • (Pi.single q 1 : m → ℂ) := by
    ext q; simp [Pi.single_apply]
  rw [h,map_sum]; exact Finset.sum_congr rfl fun q _ => map_smul _ _ _
omit [Fintype l] [DecidableEq l] in
lemma subst_comp (S : Matrix n m ℂ) (R : Matrix m l ℂ) (x : Grass n) : subst R (subst S x) = subst (S*R) x := by
  unfold subst
  have h := congrArg (fun f => f x) (ExteriorAlgebra.map_comp_map (toLin' Sᵀ) (toLin' Rᵀ))
  refine h.trans ?_
  rw [transpose_mul,toLin'_mul]
lemma subst_one (x : Grass n) : subst (1 : Matrix n n ℂ) x = x := by
  unfold subst; rw [transpose_one,toLin'_one,ExteriorAlgebra.map_id]; rfl

/-- Change of variables: the Berezin integral picks up the determinant. -/
theorem berezin_subst (R : Matrix n n ℂ) (x : Grass n) : berezinOn (subst R x) = det R * berezinOn x := by
  have h : berezinOn ∘ₗ (subst R).toLinearMap = det R • (berezinOn : Grass n →ₗ[ℂ] ℂ) := by
    refine ExteriorAlgebra.lhom_ext fun k => ?_
    ext v
    simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,LinearMap.smul_apply,smul_eq_mul]
    unfold subst berezinOn
    rw [ExteriorAlgebra.map_apply_ιMulti,ExteriorAlgebra.liftAlternating_apply_ιMulti,ExteriorAlgebra.liftAlternating_apply_ιMulti]
    split_ifs with c
    · change (Pi.basisFun ℂ n).det (⇑(toLin' Rᵀ) ∘ fun p => v _) = _
      rw [Module.Basis.det_comp,LinearMap.det_toLin',det_transpose]; rfl
    · simp
  exact congrArg (fun f => f x) h
lemma subst_form (R : Matrix n m ℂ) (M : Matrix n n ℂ) : subst R (form M) = form (Rᵀ*M*R) := by
  unfold form
  rw [map_smul]; congr 1
  simp only [map_sum,map_smul,map_mul,subst_gen,Finset.sum_mul_sum,smul_mul_smul_comm,Finset.smul_sum,smul_smul]
  simp only [Matrix.mul_apply,transpose_apply,Finset.sum_mul,Finset.sum_smul]
  -- both sides are sums over the four indices
  have e : ∀ f : n → n → m → m → Grass m, ∑ p, ∑ q, ∑ a, ∑ b, f p q a b = ∑ a, ∑ b, ∑ q, ∑ p, f p q a b := by
    intro f
    calc _ = ∑ p, ∑ a, ∑ q, ∑ b, f p q a b := Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ a, ∑ p, ∑ q, ∑ b, f p q a b := Finset.sum_comm
      _ = ∑ a, ∑ p, ∑ b, ∑ q, f p q a b := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ p, ∑ q, f p q a b := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [e]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  congr 1; ring
/-- A substitution of the Gaussian changes its matrix by congruence. -/
theorem gaussian_subst (R M : Matrix n n ℂ) : subst R (gaussianOn M) = gaussianOn (Rᵀ*M*R) := by
  unfold gaussianOn
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_smul,map_pow,subst_form]
/-- The first field of a pair of fields. -/
def first : Matrix n (n ⊕ n) ℂ := fromCols 1 0
lemma first_mul (a x y : Matrix n n ℂ) : a*first=first*fromBlocks a 0 x y := by
  have h1 := mul_fromCols a (1 : Matrix n n ℂ) (0 : Matrix n n ℂ)
  have h2 := fromCols_mul_fromBlocks (1 : Matrix n n ℂ) (0 : Matrix n n ℂ) a 0 x y
  simp only [Matrix.mul_one,Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul,add_zero] at h1 h2
  exact h1.trans h2.symm
end
end Paper
