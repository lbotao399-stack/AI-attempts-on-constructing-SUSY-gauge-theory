import ChargeLimit.JointLaw.Quadratic
import ChargeLimit.PlaquetteBounds

/-! The unnormalized Euclidean form on all 6V coefficients has the same constants as a single block. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}
variable {W F G : Fan → ℝ} {X Y : Fan} {τ : ℝ}
open Plaquette (component)
open Plaquettes (deviation width spike)
variable {g h : SU2} {v : Fin 3 → ℝ}
variable {w : Face → ℝ}
open Matrix
open Haar (Square)
open Plaquette (gram_offsite)

lemma multiply (β : ℝ) (hc : IsCutoff c) (v : Square N → ℝ) (x : Paper.Lattice N) (p : Face) :
    (Plaquette.gram N β c *ᵥ v) (x,p) =
      (Plaquette.block N β c *ᵥ (fun q => v (x,q))) p := by
  rw [mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_eq_single x]
  · simp only [constant β hc]
    rfl
  · intro z _ hz
    simp only [gram_offsite β c (p:=(x,p)) (q:=(z,_)) hz.symm,zero_mul,Finset.sum_const_zero]
  simp

theorem split (β : ℝ) (hc : IsCutoff c) (v : Square N → ℝ) :
    v ⬝ᵥ (Plaquette.gram N β c *ᵥ v) =
      ∑ x, (fun p => v (x,p)) ⬝ᵥ (Plaquette.block N β c *ᵥ (fun q => v (x,q))) := by
  simp only [dotProduct,Fintype.sum_prod_type,multiply β hc]

theorem Spectral.block_bound (H : Spectral c R) (hc : IsCutoff c) (hn : 2 ≤ N.val)
    (hb : H.threshold ≤ β) (hl : Real.log β ≤ R * count N) (w : Face → ℝ) :
    H.lo * (∑ p, w p ^ 2) ≤ β * (w ⬝ᵥ (Plaquette.block N β c *ᵥ w)) ∧
    β * (w ⬝ᵥ (Plaquette.block N β c *ᵥ w)) ≤ H.hi * (∑ p, w p ^ 2) := by
  rw [block β hc]
  exact H.bound hn hb hl _ w

theorem Spectral.full (H : Spectral c R) (hc : IsCutoff c) (hn : 2 ≤ N.val)
    (hb : H.threshold ≤ β) (hl : Real.log β ≤ R * count N) (v : Square N → ℝ) :
    H.lo * (∑ p, v p ^ 2) ≤ β * (v ⬝ᵥ (Plaquette.gram N β c *ᵥ v)) ∧
    β * (v ⬝ᵥ (Plaquette.gram N β c *ᵥ v)) ≤ H.hi * (∑ p, v p ^ 2) := by
  rw [split β hc,Fintype.sum_prod_type,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun x _ => (H.block_bound hc hn hb hl (fun p => v (x,p))).1,
    Finset.sum_le_sum fun x _ => (H.block_bound hc hn hb hl (fun p => v (x,p))).2⟩

end ChargeLimit.JointLaw
