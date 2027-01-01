import ChargeLimit.ReachBox
import ChargeLimit.ReachCore

/-! Panelwise matrix multiplication with at most six faces and twelve input coordinates per face. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}
open Haar (Edge straight)
open Chart (seed unit encode)
open FreeHessian (I idx inverse)
variable {D M K : ℝ}
open Force (Face faces visits)
open FreeHessian (touched stars active member readL firstTerm localH probe Bound ray)
variable {i j k : I N} {f : Face N} {X Y Z : Chart.Field N}

abbrev Panel (N : ℕ+) := Face N → I N → I N → ℝ

def assemble (V : Panel N) : Matrix (I N) (I N) ℝ :=
  Matrix.of fun i j => ∑ f ∈ faces N, V f i j

def Supported (V : Panel N) :=
  ∀ (f : Face N) (i k : I N), i ∉ touched f ∨ k ∉ touched f → V f i k = 0

lemma expand {V : Panel N} (h : Supported V) (R : Matrix (I N) (I N) ℝ) (i j : I N) :
    (assemble V * R) i j = ∑ f ∈ stars i, ∑ k ∈ touched f, V f i k * R k j := by
  rw [Matrix.mul_apply]
  simp only [assemble,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  have hs : stars i ⊆ faces N := fun _ hp => Force.on_face hp
  rw [← Finset.sum_subset hs (show ∀ f ∈ faces N, f ∉ stars i →
    ∑ k, V f i k * R k j = 0 from fun f hf hn => Finset.sum_eq_zero fun k _ =>
      by rw [h _ _ _ (Or.inl (mt (active hf).mpr hn)),zero_mul])]
  exact Finset.sum_congr rfl fun f _ => (Finset.sum_subset (Finset.subset_univ _)
    (fun k _ hk => by rw [h _ _ _ (Or.inr hk),zero_mul])).symm

lemma sparse {V : Panel N} (h : Supported V) {R : Matrix (I N) (I N) ℝ}
    (hk : 0 ≤ K) (hv : ∀ f, i ∈ touched f → ∀ k ∈ touched f, |V f i k * R k j| ≤ K) :
    |(assemble V * R) i j| ≤ 72 * K := by
  rw [expand h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _f ∈ stars i, 12 * K := by
      apply Finset.sum_le_sum
      intro f hf
      have hi := (active (Force.on_face hf)).mp hf
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ (hv f hi)).trans ?_)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast FreeHessian.touched_card f) hk
    _ = _ := by rw [Finset.sum_const,FreeHessian.stars_six,nsmul_eq_mul,Nat.cast_ofNat]; ring

end ChargeLimit.LocalResponse
