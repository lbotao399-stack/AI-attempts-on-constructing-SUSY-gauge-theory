import MassGrowth.Limit

/-! Invariance under independent signs forces a partner for the first row. Erasing any such pair preserves the invariance. -/
namespace XuGap.PairedCells
noncomputable section
open scoped BigOperators

section
variable {ι : Type} {k : ℕ}

def paired (f : Fin k → ι) : Prop :=
  ∀ σ : ι → ℝ, (∀ i, σ i * σ i = 1) → ∏ i, σ (f i) = 1

theorem partner {f : Fin (k+1) → ι} (a : paired f) : ∃ j : Fin k, f j.succ = f 0 := by
  classical
  by_contra! h
  let σ := fun i => if i = f 0 then (-1:ℝ) else 1
  have b : ∀ i, σ i * σ i = 1 := by intro i; unfold σ; split <;> norm_num
  have e := a σ b
  rw [Fin.prod_univ_succ] at e
  norm_num [σ,h] at e

theorem erase {f : Fin (k+2) → ι} (a : paired f) (j : Fin (k+1))
    (h : f j.succ = f 0) :
    paired (fun i => f (j.succAbove i).succ) := by
  intro σ g
  have e := a σ g
  rw [Fin.prod_univ_succ,Fin.prod_univ_succAbove _ j,h,← mul_assoc,g,one_mul] at e
  exact e

def count : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1:ℝ) * count n

theorem count_nonneg (n : ℕ) : 0 ≤ count n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [count]
  | one => simp [count]
  | more n h _ => rw [count]; positivity

end

/-! Sum the absolute row majorants only over tuples allowed by independent signs. A tuple with repeated labels may have more than one partner. -/
section
open scoped Classical
variable {ι : Type} {k : ℕ}

def weight (w : Fin k → ι → ℝ) (f : Fin k → ι) : ℝ :=
  if paired f then ∏ i, w i (f i) else 0

theorem nonnegative {w : Fin k → ι → ℝ} (h : ∀ i c, 0 ≤ w i c) (f : Fin k → ι) :
    0 ≤ weight w f := by
  unfold weight
  split
  · exact Finset.prod_nonneg fun _ _ => h _ _
  exact le_rfl

variable (w : Fin (k+2) → ι → ℝ) (h : ∀ i c, 0 ≤ w i c)

def drop (j : Fin (k+1)) : Fin k → ι → ℝ := fun i => w (j.succAbove i).succ

def join (j : Fin (k+1)) (f : Fin (k+2) → ι) : ℝ :=
  if f j.succ = f 0 then
    w 0 (f 0) * w j.succ (f 0) * weight (drop w j) (fun i => f (j.succAbove i).succ)
  else 0

include h

theorem join_nonneg (j : Fin (k+1)) (f : Fin (k+2) → ι) : 0 ≤ join w j f := by
  unfold join
  split
  · exact mul_nonneg (mul_nonneg (h _ _) (h _ _)) (nonnegative (fun _ _ => h _ _) _)
  exact le_rfl

theorem cover (f : Fin (k+2) → ι) : weight w f ≤ ∑ j, join w j f := by
  by_cases a : paired f
  · obtain ⟨j,b⟩ := partner a
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f:=fun l => join w l f)
      (fun l _ => join_nonneg w h l f) (Finset.mem_univ j))
    rw [weight,if_pos a,join,if_pos b,weight,if_pos (erase a j b),
      Fin.prod_univ_succ,Fin.prod_univ_succAbove _ j,b,← mul_assoc]
    rfl
  rw [weight,if_neg a]
  exact Finset.sum_nonneg (fun j _ => join_nonneg w h j f)

omit h in
theorem sum_join [Fintype ι] (j : Fin (k+1)) :
    ∑ f, join w j f = (∑ i, w 0 i * w j.succ i) * ∑ f, weight (drop w j) f := by
  rw [← (Fin.consEquiv (fun _ => ι)).sum_comp (join w j),Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (Fin.insertNthEquiv (fun _ => ι) j).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.consEquiv,Fin.insertNthEquiv,Equiv.coe_fn_mk,join,
    Fin.cons_succ,Fin.cons_zero,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum]

end

/-! The sum of products over all admissible tuples is bounded by the number of pairings times the product of the square-sum bounds. The number of cells does not enter. -/
section
open scoped Classical
variable {ι : Type} {k : ℕ}

variable [Fintype ι]
def size (v : ι → ℝ) := Real.sqrt (∑ i, v i ^ 2)

theorem pairing (w : Fin k → ι → ℝ) (h : ∀ i c, 0 ≤ w i c) :
    (∑ f, weight w f) ≤ count k * ∏ i, size (w i) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    have b (f : Fin 0 → ι) : paired f := by intro σ _; simp
    simp [weight,b,count]
  | one =>
    have b (f : Fin 1 → ι) : ¬paired f := by
      intro p
      obtain ⟨j,_⟩ := partner (k:=0) p
      exact Fin.elim0 j
    simp [weight,b,count]
  | more k ih _ =>
    refine (Finset.sum_le_sum (fun f _ => cover w h f)).trans ?_
    rw [Finset.sum_comm,count,Fin.prod_univ_succ, mul_assoc]
    have y (j : Fin (k+1)) : (∑ f, join w j f) ≤
        count k * (size (w 0) * ∏ i : Fin (k+1), size (w i.succ)) := by
      rw [sum_join, Fin.prod_univ_succAbove _ j]
      have z (i : Fin k) (c : ι) : 0 ≤ drop w j i c := h _ _
      refine le_trans (mul_le_mul (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
        (ih _ z) (Finset.sum_nonneg (fun f _ => nonnegative z f))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (le_of_eq ?_)
      unfold drop size
      ring
    have u := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => y j)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_succ] using u

theorem estimate (w : Fin k → ι → ℝ) (h : ∀ i c, 0 ≤ w i c)
    (B : Fin k → ℝ) (b : ∀ i, size (w i) ≤ B i) (M : ℝ) (hm : 0 ≤ M)
    (F : (Fin k → ι) → ℂ) (z : ∀ f, F f ≠ 0 → paired f)
    (t : ∀ f, ‖F f‖ ≤ M * ∏ i, w i (f i)) :
    ∑ f, ‖F f‖ ≤ M * (count k * ∏ i, B i) := by
  have u := (pairing w h).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _) (fun i _ => b i)) (count_nonneg k))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u hm)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun f _ => ?_)
  by_cases g : F f = 0
  · rw [g,norm_zero]
    exact mul_nonneg hm (nonnegative h f)
  rw [weight,if_pos (z f g)]
  exact t f

end

end
end XuGap.PairedCells
#print axioms XuGap.PairedCells.paired
#print axioms XuGap.PairedCells.partner
#print axioms XuGap.PairedCells.erase
#print axioms XuGap.PairedCells.count
#print axioms XuGap.PairedCells.count_nonneg
#print axioms XuGap.PairedCells.weight
#print axioms XuGap.PairedCells.nonnegative
#print axioms XuGap.PairedCells.drop
#print axioms XuGap.PairedCells.join
#print axioms XuGap.PairedCells.join_nonneg
#print axioms XuGap.PairedCells.cover
#print axioms XuGap.PairedCells.sum_join
#print axioms XuGap.PairedCells.size
#print axioms XuGap.PairedCells.pairing
#print axioms XuGap.PairedCells.estimate
