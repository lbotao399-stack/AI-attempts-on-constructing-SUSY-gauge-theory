import RetainedPaths.OpenPrices
import RetainedPaths.ContractionPrices
import RetainedPaths.Rescaled

/-! Send the auxiliary parameter down to zero after bounding the full signed table. Every specified long open or contraction now pays just its single stored path. No permutation of short slots is needed. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω Y : Type} {n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n)) (k : ℕ)
variable {i : Fin n} {b s h χ ε : ℝ}

open Filter Topology

theorem cost_continuous (s b h : ℝ) (l : label A C k i) :
    Continuous (fun ε => cost A C k s b h ε l) := by
  rcases l with r|(p|q) <;> simp only [cost,Sum.elim_inl,Sum.elim_inr] <;> fun_prop

variable [Fintype Y] [LinearOrder Y] (τ : ∀ i, label A C k i)

def retained (x : Ω) (y : Finset Y) :=
  slotTable (openRead A C k x) (pairRead A C k x) τ y

theorem fixed_read (ha : 0 ≤ α) (hh : 0 ≤ h) (o : A.cap s)
    (q : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) (x : Finset Y → Ω) :
    (∑ y : Finset Y, h^y.card * ‖retained A C k τ (x y) y‖) ≤
      ∏ i, cost A C k s b h 0 (τ i) := by
  have t : Continuous (fun ε => ∏ i, cost A C k s b h ε (τ i)) :=
    continuous_finsetProd _ (fun i _ => cost_continuous A C k s b h (τ i))
  refine ge_of_tendsto (t.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  exact rescaled (fun x => pickOpen (openRead A C k x) τ)
    (fun x => pickPair (pairRead A C k x) τ) hh
    (fun i => raise_pos A C k he (τ i)) (fun i y => opening_nn A C k he y (τ i))
    (fun x i y => opening_entry A C k ha he x y (τ i)) (fun i => opening_total A C k o (τ i) ε)
    (fun x i => contraction_total A C k ha he q x (τ i) τ)
    (fun i => cost_at A C k he (τ i)) x

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.cost_continuous
#print axioms XuGap.RetainedPaths.retained
#print axioms XuGap.RetainedPaths.fixed_read
