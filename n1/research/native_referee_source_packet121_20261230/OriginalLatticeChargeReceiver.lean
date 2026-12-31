import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

noncomputable section
namespace OriginalLatticeChargeReceiver
open Filter

/-- The exact charge phases on U01 spin slots (grading ++--). -/
def phase (α : Fin 4) : ℂ := if α.val < 2 then Complex.I else -Complex.I

theorem phase_sq (α : Fin 4) : phase α ^ 2 = -1 := by
  by_cases h : α.val < 2
  · simp [phase, h, Complex.I_sq]
  · simp [phase, h, Complex.I_sq]

theorem phase_four (α : Fin 4) : phase α ^ 4 = 1 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,phase_sq]
  norm_num

/-- Original Raw free-algebra action, for the actual factor-character function. -/
def charMap {F : Type*} (p : F→ℂ) : FreeAlgebra ℂ F →ₐ[ℂ] FreeAlgebra ℂ F :=
  FreeAlgebra.lift ℂ (fun x => p x • FreeAlgebra.ι ℂ x)

theorem charMap_gen {F : Type*} (p : F→ℂ) (x : F) :
    charMap p (FreeAlgebra.ι ℂ x) = p x • FreeAlgebra.ι ℂ x := by
  simp [charMap]

theorem charMap_four {F : Type*} (p : F→ℂ) (h : ∀ x, p x ^ 4 = 1)
    (P : FreeAlgebra ℂ F) :
    charMap p (charMap p (charMap p (charMap p P))) = P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x =>
    simp only [charMap_gen,map_smul,smul_smul]
    rw [show p x * p x * p x * p x = p x ^ 4 by ring, h,one_smul]
  | add x y hx hy => simp only [map_add,hx,hy]
  | mul x y hx hy => simp only [map_mul,hx,hy]

/-- Multiplying words by the product character preserves every support/weight. -/
theorem charMap_word {F : Type*} (p : F→ℂ) (l : List F) :
    charMap p ((l.map (FreeAlgebra.ι ℂ)).prod) =
    (l.map p).prod • (l.map (FreeAlgebra.ι ℂ)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,map_mul,charMap_gen,ih]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]

/-- Evaluator on phase-changed smooth fields; equality at generators
suffices for the entire raw polynomial. -/
theorem evaluation_char {F A : Type*} [Ring A] [Algebra ℂ A]
    (p : F→ℂ) (e e' : FreeAlgebra ℂ F →ₐ[ℂ] A)
    (h : ∀ x, e' (FreeAlgebra.ι ℂ x) = p x • e (FreeAlgebra.ι ℂ x))
    (P : FreeAlgebra ℂ F) :
    e (charMap p P) = e' P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => rw [charMap_gen,map_smul,h]
  | add x y hx hy => simp only [map_add,hx,hy]
  | mul x y hx hy => simp only [map_mul,hx,hy]

open scoped BigOperators
/-- The raw character depends on the letter only, not on color. -/
def colorTurn {L C : Type*} [Fintype C] (m : C→C→ℂ) :
    FreeAlgebra ℂ (L×C) →ₐ[ℂ] FreeAlgebra ℂ (L×C) :=
  FreeAlgebra.lift ℂ fun lc => ∑ b, m lc.2 b • FreeAlgebra.ι ℂ (lc.1,b)

theorem char_colorTurn {L C : Type*} [Fintype C] (p : L→ℂ) (m : C→C→ℂ)
    (P : FreeAlgebra ℂ (L×C)) :
    charMap (fun lc : L×C => p lc.1) (colorTurn m P) =
    colorTurn m (charMap (fun lc : L×C => p lc.1) P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x =>
    simp only [charMap_gen,colorTurn,FreeAlgebra.lift_ι_apply,map_sum,map_smul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    simp only [smul_smul,mul_comm]
  | add x y hx hy => simp only [map_add,hx,hy]
  | mul x y hx hy => simp only [map_mul,hx,hy]

/-- Quotient order four through the actual Raw-classicalZero shape. -/
def quotientChar {F : Type*} (p : F→ℂ) (K : Submodule ℂ (FreeAlgebra ℂ F))
    (hk : ∀ P ∈ K, charMap p P ∈ K) :
    (FreeAlgebra ℂ F ⧸ K) →ₗ[ℂ] (FreeAlgebra ℂ F ⧸ K) :=
  K.mapQ K (charMap p).toLinearMap (fun P hP => hk P hP)

theorem quotientChar_mk {F : Type*} (p : F→ℂ)
    (K : Submodule ℂ (FreeAlgebra ℂ F))
    (hk : ∀ P ∈ K, charMap p P ∈ K) (P : FreeAlgebra ℂ F) :
    quotientChar p K hk (K.mkQ P) = K.mkQ (charMap p P) := rfl

theorem quotientChar_four {F : Type*} (p : F→ℂ)
    (K : Submodule ℂ (FreeAlgebra ℂ F))
    (hk : ∀ P ∈ K, charMap p P ∈ K) (h : ∀ x, p x ^ 4 = 1)
    (x : FreeAlgebra ℂ F ⧸ K) :
    quotientChar p K hk (quotientChar p K hk (quotientChar p K hk
      (quotientChar p K hk x))) = x := by
  obtain ⟨P, rfl⟩ := K.mkQ_surjective x
  rw [quotientChar_mk,quotientChar_mk,quotientChar_mk,quotientChar_mk,charMap_four p h]

/-- Literal two-stage Tiny definition in XiSymmetry, with fixed-period
threshold allowed to depend on period. -/
def Tiny (F : ℕ→ℕ→ℂ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖F i N‖ < ε

/-- Exact #1884/#1910 client: if two raw words have small ordinary/ordered
remainders and the centered ordered words are exactly equal for late cutoffs,
their raw difference is Tiny. No raw equivariance is assumed. -/
theorem corrected_word_tiny
    (raw raw' ord ord' : ℕ→ℕ→ℂ)
    (h : Tiny fun i N => raw i N - ord i N)
    (h' : Tiny fun i N => raw' i N - ord' i N)
    (eq : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ord' i N = ord i N) :
    Tiny fun i N => raw' i N - raw i N := by
  intro ε he
  filter_upwards [h (ε/2) (half_pos he),h' (ε/2) (half_pos he),eq] with i hi hi' hie
  filter_upwards [hi,hi',hie] with N hN hN' hNe
  have ht : raw' i N - raw i N = (raw' i N - ord' i N) + (-(raw i N - ord i N)) := by
    rw [hNe]; ring
  rw [ht]
  calc
    ‖(raw' i N - ord' i N) + -(raw i N - ord i N)‖
      ≤ ‖raw' i N - ord' i N‖ + ‖-(raw i N - ord i N)‖ := norm_add_le _ _
    _ = ‖raw' i N - ord' i N‖ + ‖raw i N - ord i N‖ := by rw [norm_neg]
    _ < ε := by linarith

/-- All late fixed-period ordinary residuals tending to zero imply the exact
nested Tiny; it does not demand a common cutoff threshold. -/
theorem fixed_period_tiny (F : ℕ→ℕ→ℂ) (h : ∀ᶠ i in atTop,
    ∀ ε : ℝ, 0<ε → ∀ᶠ N in atTop, ‖F i N‖ < ε) : Tiny F := by
  intro ε he
  filter_upwards [h] with i hi
  exact hi ε he

#print axioms phase_four
#print axioms charMap_four
#print axioms charMap_word
#print axioms evaluation_char
#print axioms char_colorTurn
#print axioms quotientChar_four
#print axioms corrected_word_tiny
#print axioms fixed_period_tiny
end OriginalLatticeChargeReceiver
