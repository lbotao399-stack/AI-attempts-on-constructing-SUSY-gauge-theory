import SeaVariation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Pair the final occurrence either with its neighbor or with an earlier
slot. In the latter case the neighbor replaces that slot with one minus.
The input labels can be the positions themselves, even for coincident rows. -/

noncomputable section
open Finset
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1000000

variable {δ α : Type*}

def Plan : ℕ → Type
  | 0 => Unit
  | n+1 => Option (Fin (2*n)) × Plan n

def plans : (n : ℕ) → Finset (Plan n)
  | 0 => {()}
  | n+1 => Finset.univ ×ˢ plans n

def leading {k : ℕ} (f : Fin (k+2) → δ) (j : Fin k) := f (Fin.castAdd 2 j)
def penultimate {k : ℕ} (f : Fin (k+2) → δ) := f (Fin.natAdd k (0 : Fin 2))
def finalRow {k : ℕ} (f : Fin (k+2) → δ) := f (Fin.natAdd k (1 : Fin 2))

def rest {k : ℕ} (f : Fin (k+2) → δ) : Option (Fin k) → Fin k → δ
  | none => leading f
  | some j => Function.update (leading f) j (penultimate f)

def line {k : ℕ} (f : Fin (k+2) → δ) (B : δ → δ → ℂ) : Option (Fin k) → ℂ
  | none => B (finalRow f) (penultimate f)
  | some j => -B (finalRow f) (leading f j)

def entries : (n : ℕ) → Plan n → (Fin (2*n) → δ) → (δ → δ → ℂ) → Fin n → ℂ
  | 0, _, _, _, i => Fin.elim0 i
  | n+1, p, f, B, i => Fin.cases
      (line (k := 2*n) f B p.1) (entries n p.2 (rest (k := 2*n) f p.1) B) i

def wick (n : ℕ) (f : Fin (2*n) → δ) (B : δ → δ → ℂ) : ℂ :=
  ∑ p ∈ plans n, ∏ i, entries n p f B i

theorem wick_empty (f : Fin (2*0) → δ) (B : δ → δ → ℂ) : wick 0 f B = 1 := by
  simp [wick,plans]

theorem wick_step (n : ℕ) (f : Fin (2*(n+1)) → δ) (B : δ → δ → ℂ) :
    wick (n+1) f B =
      B (finalRow (k := 2*n) f) (penultimate (k := 2*n) f) *
        wick n (leading (k := 2*n) f) B -
      ∑ j : Fin (2*n), B (finalRow (k := 2*n) f) (leading f j) *
        wick n (Function.update (leading f) j (penultimate (k := 2*n) f)) B := by
  unfold wick
  rw [plans]
  refine (Finset.sum_product (univ : Finset (Option (Fin (2*n)))) (plans n)
    (fun p => ∏ i, entries (n+1) p f B i)).trans ?_
  rw [Fintype.sum_option]
  simp only [Fin.prod_univ_succ,entries,Fin.cases_zero,Fin.cases_succ,line,rest,
    neg_mul,sum_neg_distrib,← mul_sum,sub_eq_add_neg]

theorem entries_sum (s : Finset α) (X : α → δ → δ → ℂ) (n : ℕ)
    (p : Plan n) (f : Fin (2*n) → δ) (i : Fin n) :
    entries n p f (fun v u => ∑ c ∈ s, X c v u) i =
      ∑ c ∈ s, entries n p f (X c) i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [entries,Fin.cases_zero]
      cases h : p.1 <;> simp [line,sum_neg_distrib]
    · simp only [entries,Fin.cases_succ]
      apply ih

/-- Summation of all independent heights returns the same signed polynomial.
No use is made of the cardinality of a spectral subspace. -/
theorem wick_resolved (s : Finset α) (X : α → δ → δ → ℂ)
    (B : δ → δ → ℂ) (hB : ∀ v u, B v u = ∑ c ∈ s, X c v u)
    (n : ℕ) (f : Fin (2*n) → δ) :
    wick n f B =
      ∑ p ∈ plans n, ∑ h ∈ Fintype.piFinset (fun _ : Fin n => s),
        ∏ i, entries n p f (X (h i)) i := by
  have he : B = fun v u => ∑ c ∈ s, X c v u := funext fun v => funext (hB v)
  rw [he,wick]
  apply sum_congr rfl
  intro p _
  simp_rw [entries_sum]
  exact (Finset.sum_prod_piFinset s (fun i c => entries n p f (X c) i)).symm

#print axioms XuGap.PositiveHistory.wick_empty
#print axioms XuGap.PositiveHistory.wick_step
#print axioms XuGap.PositiveHistory.entries_sum
#print axioms XuGap.PositiveHistory.wick_resolved

end XuGap.PositiveHistory
