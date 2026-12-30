import Signs
import Mathlib.LinearAlgebra.Matrix.Defs

/-! The two hypotheses used for the terminal wave have exactly the content of
    the original row and empty identities after reduction of abbreviations. -/
set_option autoImplicit false
noncomputable section
open Majorana1655
open scoped Matrix
namespace Actual1655
variable {I : Type} [LinearOrder I]

def affine (A C : Matrix I I ℂ) (m : ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => A i j + (C i j - A i j)*m

omit [LinearOrder I] in
theorem affine_skew (A C : Matrix I I ℂ) (hA : Aᵀ = -A) (hC : Cᵀ = -C) (m : ℂ) :
    (affine A C m)ᵀ = -affine A C m := by
  ext i j
  have a : A j i = -A i j := Matrix.ext_iff.mpr hA i j
  have c : C j i = -C i j := Matrix.ext_iff.mpr hC i j
  simp only [Matrix.transpose_apply,affine,Matrix.of_apply,Matrix.neg_apply,a,c]
  ring

def onWave (p : Finset I → ℂ) (xs : List I) (w : ℂ) := w * p xs.toFinset

theorem laplaceInput (A C : Matrix I I ℂ) (m : ℂ) (p : Finset I → ℂ) (vac : p ∅ = 1)
    (spread : ∀ s : Finset I, ∀ i ∈ s, rankSign i s * p s =
      ∑ j ∈ s.erase i, affine A C m i j * (rankSign j (s.erase i) * p ((s.erase i).erase j))) :
    LaplaceInput A C m increasing (onWave p) := by
  constructor
  · intro x xs h c hc
    exact (choiceFacts (headData h).2.1 c hc).2.1
  · intro w
    simp [onWave,vac]
  · intro x xs h w
    obtain ⟨_,tail,fresh⟩ := headData h
    have row := spread (x :: xs).toFinset x (by simp)
    have d : (x::xs).toFinset.erase x = xs.toFinset := by simp [fresh]
    rw [headSign h,one_mul,d] at row
    unfold onWave
    rw [row,Finset.mul_sum]
    symm
    apply choicesSum tail
    intro c hc
    obtain ⟨_,_,erase,sign⟩ := choiceFacts tail c hc
    rw [sign,erase]
    simp only [affine,Matrix.of_apply]
    ring

/-- The wave coefficients of prepending one creation row per source.
    The extra sign moves the remaining sources past this field when needed. -/
def cofactor (left : Bool) (p : Finset I → ℂ) :
    List (I → ℂ) → Finset I → ℂ
  | [], s => p s
  | r::rs, s => signed (left && (rs.length % 2 == 1))
      (∑ j ∈ s, r j * (rankSign j s * cofactor left p rs (s.erase j)))

theorem signed_step (u v : Bool) (a b c : ℂ) :
    signed (xor u v) (a*b) * c = a * signed v (b * (signed u 1 * c)) := by
  cases u <;> cases v <;> simp [signed,mul_assoc]

omit [LinearOrder I] in
theorem multiply_signed (v : Bool) (s : Finset I) (f : I → ℂ) (w : ℂ) :
    w * signed v (∑ j ∈ s, f j) = ∑ j ∈ s, w * signed v (f j) := by
  cases v <;> simp [signed,Finset.mul_sum,Finset.sum_neg_distrib]

theorem ordered_eval (A C : Matrix I I ℂ) (m : ℂ) (p : Finset I → ℂ)
    (input : LaplaceInput A C m increasing (onWave p)) (left : Bool)
    (d : ℕ) (rs : List (I → ℂ)) (xs : List I) (w : ℂ)
    (h : increasing xs) (size : xs.length = 2*d + rs.length) :
    mass (ordered left A C d rs xs w) (powers m) =
      w * cofactor left p rs xs.toFinset := by
  induction rs generalizing xs w with
  | nil =>
    rw [ordered,cofactor]
    exact laplace_eval complexLaws A C m increasing (onWave p) input d xs h (by simpa using size) w
  | cons r rs ih =>
    rw [ordered,cofactor,multiply_signed]
    let f := fun c : Choice I =>
      w * signed (left && (rs.length % 2 == 1))
        (r c.slot * (rankSign c.slot xs.toFinset * cofactor left p rs (xs.toFinset.erase c.slot)))
    refine (eval_sum complexLaws _ _ _ f ?_).trans (choicesSum h f _ (fun _ _ => rfl))
    intro c hc
    obtain ⟨_,inc,erase,sign⟩ := choiceFacts h c hc
    have count := rest_size hc
    simp only [List.length_cons] at size
    dsimp only [f]
    rw [ih c.rest _ inc (by omega),signed_step,sign,erase,mul_one]

theorem ordered_saturation (A C : Matrix I I ℂ) (m : ℂ) (p : Finset I → ℂ)
    (input : LaplaceInput A C m increasing (onWave p)) (left : Bool)
    (d : ℕ) (rs : List (I → ℂ)) (xs : List I)
    (h : increasing xs) (size : xs.length = 2*d + rs.length) :
    cofactor left p rs xs.toFinset =
      saturation (numerator left A C d rs xs) (fun j => diffs (d-j) (powers m) j) := by
  rw [← ordered_transform complexLaws.toLaws,numerator,ordered_eval A C m p input left d rs xs 1 h size,
    one_mul]

#print axioms affine_skew
#print axioms laplaceInput
#print axioms cofactor
#print axioms signed_step
#print axioms multiply_signed
#print axioms ordered_eval
#print axioms ordered_saturation
end Actual1655
