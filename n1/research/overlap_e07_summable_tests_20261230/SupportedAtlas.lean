import CutoffEstimates
import AtlasTransfer

/-!
# Local test recovery for a finite family of supported lifts

The j-th larger support K j, cutoff M j and jet bounds are fixed
before taking a supremum. A map is only evaluated on smooth functions
vanishing outside the corresponding larger support.
-/
noncomputable section
open UnitAddTorus Finset Filter Topology
namespace E07.Review
variable {A U Z V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {p : ℕ}

def liftCost (h : ℕ) (M : Jet p) (C : ℝ) : ℝ :=
  (2^h * ‖window h M‖) * (C * (2 * Real.pi)^h * (2 * 4^p))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem supported_assignment (h : ℕ) (s : Finset A) (z : Finset Z)
    (K : Z → Set (UnitAddTorus (Fin p)))
    (T : ∀ j, A → boxSpace (K j) →ₗ[ℂ] V)
    (M : Z → Jet p) (J : Z → U → Jet p) (d : Z → A → U → ℂ)
    (C b : Z → ℝ) (hC : ∀ j ∈ z, 0 ≤ C j) (hb : ∀ j ∈ z, 0 ≤ b j)
    (smooth : ∀ j, SmoothJet (M j))
    (off : ∀ j x, x ∉ K j → M j [] x = 0)
    (hd : ∀ j u, SmoothJet (J j u))
    (small : ∀ j u x, x ∉ K j → J j u [] x = 0)
    (plateau : ∀ j ∈ z, ∀ u x, J j u [] x ≠ 0 → M j [] x = 1)
    (bound : ∀ j ∈ z, ∀ u a, a.length ≤ h + (p+1) → ‖J j u a‖ ≤ C j)
    (sign : ∀ j ∈ z, ∀ i ∈ s, ∀ u, ‖d j i u‖ ≤ 1)
    (common : ∀ j ∈ z, BoxBound h s (T j) (b j)) :
    ∑ i ∈ s, sSup (Set.range fun u =>
      ‖∑ j ∈ z, d j i u • T j i (boxTest (J j u) (hd j u) (small j u))‖) ≤
      ∑ j ∈ z, b j * liftCost h (M j) (C j) := by
  let R := fun j i => (T j i).comp (multiplyCutoff h (M j) (smooth j) (off j))
  let cost := fun j => b j * (2^h * ‖window h (M j)‖)
  have hp (j : Z) (hj : j ∈ z) : 0 ≤ cost j :=
    mul_nonneg (hb _ hj) (by positivity)
  have test := atlas_bound s z R J d C cost hC hp hd bound sign
    (fun j hj => (common _ hj).pull_cutoff (hb j hj) (M j) (smooth j) (off j))
  refine le_trans ?_ (test.trans ?_)
  · apply le_of_eq
    refine sum_congr rfl fun i _ => ?_
    apply congrArg (sSup : Set ℝ → ℝ)
    apply congrArg (Set.range : (U → ℝ) → Set ℝ)
    funext u
    apply congrArg norm
    refine sum_congr rfl fun j hj => ?_
    simp only [R,LinearMap.comp_apply,cutoff_recovers _ _ _ _ _ _ (small j u) (plateau j hj u)]
  · apply le_of_eq
    refine sum_congr rfl fun j _ => ?_
    simp only [cost,liftCost,mul_assoc]

#print axioms E07.Review.liftCost
#print axioms E07.Review.supported_assignment
end E07.Review
