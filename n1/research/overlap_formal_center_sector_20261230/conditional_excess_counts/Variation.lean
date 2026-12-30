import Comparison

namespace SignedSweep
open Conditioned

/- Finite matched quadrature in equal or arbitrary positive units.
   Each average already includes its bin weight. The middle value
   uses the coarse count under the original fine likelihood. -/
structure Bin where
  fine : Int
  middle : Int
  coarse : Int
  allowance : Int

def Good (p : Bin) : Prop :=
  p.middle ≤ p.fine ∧ p.middle - p.coarse ≥ -p.allowance ∧
    p.middle - p.coarse ≤ p.allowance

def magnitude (a : Int) := max a (-a)

theorem absCost (p : Bin) (h : Good p) :
    magnitude (p.fine - p.coarse) ≤ p.fine - p.coarse + 2*p.allowance := by
  unfold Good at h
  unfold magnitude
  omega

theorem pairCost (p q : Bin) (hp : Good p) (hq : Good q) :
    magnitude (max (p.fine-q.fine) 0 - max (p.coarse-q.coarse) 0) ≤
      (p.fine-p.coarse) + (q.fine-q.coarse) + 2*(p.allowance+q.allowance) := by
  have u := absCost p hp
  have v := absCost q hq
  unfold magnitude at *
  omega

def surplus (p : Bin × Bin) := max (p.1.fine-p.2.fine) 0

def transported (p : Bin × Bin) := max (p.1.coarse-p.2.coarse) 0

def difference (p : Bin × Bin) :=
  (p.1.fine - p.1.coarse) + (p.2.fine - p.2.coarse)

def price (p : Bin × Bin) := p.1.allowance + p.2.allowance

theorem sweep (xs : List (Bin × Bin)) (h : ∀ p ∈ xs, Good p.1 ∧ Good p.2) :
    magnitude (total xs surplus - total xs transported) ≤
       total xs difference + 2 * total xs price := by
  induction xs with
  | nil => simp [total,magnitude]
  | cons p xs ih =>
    have hi := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p (by simp)
    have hu := pairCost p.1 p.2 hp.1 hp.2
    change magnitude (surplus p + total xs surplus -
        (transported p + total xs transported)) ≤
        difference p + total xs difference + 2*(price p + total xs price)
    unfold magnitude at *
    simp only [surplus,transported,difference,price] at hi ⊢
    omega

/- Produce a good bin from nonnegative likelihood weights.
   An absolute bound on each weight discrepancy may be asymmetric. -/
theorem goodBin {α : Type} (fields : List α) (a b u v d : α → Int)
    (ord : ∀ i ∈ fields, 0 ≤ b i ∧ b i ≤ a i)
    (wt : ∀ i ∈ fields, 0 ≤ u i ∧ -(d i) ≤ u i-v i ∧ u i-v i ≤ d i) :
    Good ⟨total fields (fun i => u i*a i),
          total fields (fun i => u i*b i),
          total fields (fun i => v i*b i),
          total fields (fun i => d i*b i)⟩ := by
  induction fields with
  | nil => simp [Good,total]
  | cons p fields ih =>
    have hi := ih (fun i h => ord i (List.mem_cons_of_mem _ h))
                  (fun i h => wt i (List.mem_cons_of_mem _ h))
    obtain ⟨hb,hba⟩ := ord p (by simp)
    obtain ⟨hu,hl,hr⟩ := wt p (by simp)
    have x := Int.mul_le_mul_of_nonneg_left hba hu
    have y := Int.mul_le_mul_of_nonneg_right hl hb
    have z := Int.mul_le_mul_of_nonneg_right hr hb
    rw [Int.neg_mul,Int.sub_mul] at y
    rw [Int.sub_mul] at z
    simp only [Good,total,List.map_cons,List.sum_cons] at hi ⊢
    omega

end SignedSweep
