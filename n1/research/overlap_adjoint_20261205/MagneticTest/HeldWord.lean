import HeldGas

/-!
# A signed tagged terminal term, retaining the two separate exponentials
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}

structure Tagged (n : ℕ) where
  base : State n
  bounded : ‖base‖ ≤ 1
  A : Source n → State n →ₗ[ℂ] State n
  letters_ok : boundedLetters A
  regular : WordSum n
  graph : WordSum n
  ι : Type
  members : List ι
  term : ι → WordSum n
  ok : List ι → Bool
  scalar : ℂ
  exponent : ℝ
  scale : ‖scalar‖ ≤ Real.exp exponent

def Tagged.price (t : Tagged n) :=
  t.exponent + ((wordCost 1 t.regular + hitCost t.term t.members) + wordCost 1 t.graph)

def Tagged.vector (t : Tagged n) (K : ℕ) :=
  t.scalar • plainAction t.A
    (wordTimes (fullSeries t.regular K) (pack t.term t.members t.ok))
    (plainAction basicLetter (fullSeries t.graph K) t.base)

theorem tagged_vector (t : Tagged n) (K : ℕ) : ‖t.vector K‖ ≤ Real.exp t.price := by
  rw [Tagged.vector,norm_smul,Tagged.price,Real.exp_add]
  refine mul_le_mul t.scale ?_ (norm_nonneg _) (Real.exp_pos _).le
  rw [Real.exp_add]
  refine (plain_bound t.letters_ok _ _).trans (mul_le_mul (regular_gas _ _ _ _ _)
    ?_ (norm_nonneg _) (Real.exp_pos _).le)
  have b := (plain_bound (basic_bounded n) (fullSeries t.graph K) t.base).trans
    (mul_le_mul (full_bound _ _) t.bounded (norm_nonneg _) (Real.exp_pos _).le)
  rwa [mul_one] at b

def Tagged.read [NeZero n] (t : Tagged n) (K : ℕ) := (⟪plusKet n,t.vector K⟫_ℂ).re

theorem tagged_read [NeZero n] (t : Tagged n) (K : ℕ) : |t.read K| ≤ Real.exp t.price := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [plus_unit,one_mul]
  exact tagged_vector t K

structure AtSites (t : Tagged n) (M : ℝ) where
  classicalPart : Site n → ℝ
  regular : Site n → ℝ
  gas : Site n → ℝ
  graph : Site n → ℝ
  gauge : t.exponent ≤ ∑ i, classicalPart i
  rows : wordCost 1 t.regular ≤ ∑ i, regular i
  hits : hitCost t.term t.members ≤ ∑ i, gas i
  matrix : wordCost 1 t.graph ≤ ∑ i, graph i
  bound : ∀ i, classicalPart i + ((regular i + gas i) + graph i) ≤ M

theorem price_by_site {t : Tagged n} {M : ℝ} (a : AtSites t M) : t.price ≤ M*(n:ℝ)^4 := by
  refine (add_le_add a.gauge (add_le_add (add_le_add a.rows a.hits) a.matrix)).trans ?_
  simp only [←sum_add_distrib]
  refine (sum_le_sum fun i _ => a.bound i).trans_eq ?_
  simp [Site,mul_comm]
  left
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.tagged_vector
#print axioms XuGap.MagneticGrid.tagged_read
#print axioms XuGap.MagneticGrid.price_by_site
