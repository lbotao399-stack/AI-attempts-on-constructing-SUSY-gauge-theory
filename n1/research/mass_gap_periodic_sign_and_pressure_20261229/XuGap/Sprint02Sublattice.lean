import XuGap.Sprint02StationaryDelta
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
Exact criterion when a stationary coefficient really depends on the
first child. The relevant column sum is over a fixed landing residue.
No sublattice covariance of the input array is postulated.
-/

noncomputable section
namespace XuGap.Sprint02
variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : ℕ} [NeZero L]

def sourceIndex (r : I → Site) : Equiv.Perm (Digit L × I) where
  toFun p := (p.1 - residue L (r p.2), p.2)
  invFun p := (p.1 + residue L (r p.2), p.2)
  left_inv p := by simp
  right_inv p := by simp

def column (r : I → Site) (d : Digit L → I → E) (a : Digit L) :=
  ∑' i, d (a - residue L (r i)) i

theorem stationary_regroup (r : I → Site) (d : Digit L → I → E)
    (hd : Summable (fun p : Digit L × I => ‖d p.1 p.2‖))
    (K : Digit L → E →L[ℝ] E) :
    HasSum (fun p : Digit L × I => K (p.1 + residue L (r p.2)) (d p.1 p.2))
      (∑ a, K a (column r d a)) := by
  let g := fun p : Digit L × I => d (p.1 - residue L (r p.2)) p.2
  have hg : Summable (fun p => ‖g p‖) := (sourceIndex r).summable_iff.mpr hd
  let f := fun p : Digit L × I => K p.1 (g p)
  have hf : Summable f := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun a => ?_, (hasSum_fintype _).summable⟩
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => (K a).le_opNorm _)
      ((hg.prod_factor a).mul_left ‖K a‖)
  have ht : (∑' p, f p) = ∑ a, K a (column r d a) := by
    rw [hf.tsum_prod, tsum_fintype]
    exact Finset.sum_congr rfl fun a _ =>
      ((K a).hasSum (hg.prod_factor a).of_norm.hasSum).tsum_eq
  apply (sourceIndex r).hasSum_iff.mp
  have hs := hf.hasSum
  rw [ht] at hs
  change HasSum (fun p : Digit L × I =>
    K (p.1 - residue L (r p.2) + residue L (r p.2)) (g p)) _
  simpa only [sub_add_cancel] using hs

theorem stationary_criterion (r : I → Site) (d : Digit L → I → E)
    (hd : Summable (fun p : Digit L × I => ‖d p.1 p.2‖)) :
    (∀ K : Digit L → E →L[ℝ] E, HasSum
      (fun p : Digit L × I => K (p.1 + residue L (r p.2)) (d p.1 p.2)) 0) ↔
      ∀ a, column r d a = 0 := by
  classical
  constructor
  · intro hz a
    let K : Digit L → E →L[ℝ] E := fun b =>
      if b = a then ContinuousLinearMap.id ℝ E else 0
    have he := (stationary_regroup r d hd K).unique (hz K)
    rw [Finset.sum_eq_single a] at he
    · simpa [K] using he
    · intro b _ hba; simp [K, hba]
    · simp
  · intro hc K
    simpa [hc] using stationary_regroup r d hd K

/-- A landing-preserving reflection suffices even if the two emitting
children have different charts. The displacement r may cross the seam. -/
theorem reflected_response (d : Digit L → Site → E)
    (hd : Summable (fun p : Digit L × Site => ‖d p.1 p.2‖))
    (h : ∀ u r, d (u + residue L r + residue L r) (-r) = -d u r)
    (K : Digit L → E →L[ℝ] E) :
    HasSum (fun p : Digit L × Site => K (p.1 + residue L p.2) (d p.1 p.2)) 0 := by
  apply (stationary_criterion id d hd).mpr _ K
  intro a
  have hg : Summable (fun p : Digit L × Site => ‖d (p.1 - residue L p.2) p.2‖) :=
    (sourceIndex id).summable_iff.mpr hd
  refine odd_total (fun r => d (a - residue L r) r) (hg.prod_factor a) ?_
  intro r
  have he : residue L (-r) = -residue L r := by funext k; simp [residue]
  simpa [he, sub_neg_eq_add] using h (a - residue L r) r

end XuGap.Sprint02

#print axioms XuGap.Sprint02.stationary_regroup
#print axioms XuGap.Sprint02.stationary_criterion
#print axioms XuGap.Sprint02.reflected_response
