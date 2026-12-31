import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace ResetMobiusForwardMoment

def parts {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::xs => parts xs ++ (parts xs).map (fun s => x::s)

def mob {α : Type} : List α → (List α → ℝ) → ℝ
  | [], f => f []
  | x::xs, f => mob xs (fun t => f (x::t) - f t)

theorem mob_reconstruct {α : Type} (xs : List α) (f : List α → ℝ) :
    ((parts xs).map (fun s => mob s f)).sum = f xs := by
  induction xs generalizing f with
  | nil => simp [parts,mob]
  | cons x xs ih =>
    simp only [parts,List.map_append,List.sum_append,List.map_map,Function.comp_def,mob]
    rw [ih f, ih (fun t => f (x::t) - f t)]
    ring

def walsh : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => (walsh n (fun t => f (true::t)) -
                 walsh n (fun t => f (false::t))) / 2

theorem walsh_smul (n : ℕ) (a : ℝ) (f : List Bool → ℝ) :
    walsh n (fun t => a * f t) = a * walsh n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [walsh]
    rw [ih (fun t=>f (true::t)),ih (fun t=>f (false::t))]
    ring

def maskprod : List Bool → List Bool → ℝ
  | m::ms, x::xs => (if m then (if x then 1 else -1) else 1)*maskprod ms xs
  | _, _ => 1

theorem contrast_mask (ms : List Bool) :
    walsh ms.length (maskprod ms) = if false ∈ ms then 0 else 1 := by
  induction ms with
  | nil => simp [walsh,maskprod]
  | cons m ms ih =>
    cases m
    · simp only [List.length_cons,walsh,maskprod,Bool.false_eq_true,ite_false,one_mul]
      simp
    · simp only [List.length_cons,walsh,maskprod,ite_true, Bool.false_eq_true,ite_false,one_mul]
      have h := walsh_smul ms.length (-1) (maskprod ms)
      rw [h,ih]
      simp only [List.mem_cons,Bool.false_eq_true,false_or]
      split <;> ring

theorem contrast_irrel_head (n : ℕ) (f : List Bool → ℝ) :
    walsh (n+1) (fun t => f t.tail) = 0 := by simp [walsh]

theorem tree_price (ζ s ell cov dia : ℝ) (hζ : 0 ≤ ζ) (hs : 0≤s)
    (hc : cov ≤ 1+ell) (hd : dia ≤ ell+2) :
    Real.exp (ζ*cov+s*dia) ≤ Real.exp (ζ+2*s)*Real.exp ((ζ+s)*ell) := by
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hc hζ,mul_le_mul_of_nonneg_left hd hs]

theorem cover_contrast_fee (a c r k ζ v logK cov : ℝ) (ha:0≤a) (hz:0≤ζ) (hv:0<v)
    (hk:k≤v*cov) :
    a * Real.exp (-c*r+k*(ζ/v-logK)) ≤
      a * Real.exp (-c*r-k*logK) * Real.exp (ζ*cov) := by
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ ha
  apply Real.exp_le_exp.mpr
  have h1 : k/v ≤ cov := by
    apply (div_le_iff₀ hv).2
    simpa only [mul_comm cov v] using hk
  have h2 := mul_le_mul_of_nonneg_left h1 hz
  calc
    -c*r+k*(ζ/v-logK) = -c*r-k*logK+ζ*(k/v) := by ring
    _ ≤ -c*r-k*logK+ζ*cov := by linarith only [h2]

theorem contrast_exponent_positive (c r k b : ℝ) (hr:0≤r) (_hc:0≤c)
    (hb:0<b) (hk:r*r≤k) (hbig:2*c≤b*r) :
    -c*r+k*b ≥ b*r*r/2 := by
  have h1:=mul_le_mul_of_nonneg_right hk hb.le
  have h2:=mul_le_mul_of_nonneg_right hbig hr
  nlinarith only [h1,h2]

#print axioms mob_reconstruct
#print axioms walsh_smul
#print axioms contrast_mask
#print axioms contrast_irrel_head
#print axioms tree_price
#print axioms cover_contrast_fee
#print axioms contrast_exponent_positive
end ResetMobiusForwardMoment
