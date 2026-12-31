import BoundaryWords.ProfileGrowth

/-! The lattice smearing factor cancels the site count exactly. Only the physical period to the fourth power remains. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeDag.Symmetry LatticeDag.OneMap
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords
variable {tr : Trajectory} {k r d : ℕ} {R : Renormalization tr}
variable {V : Label} {n : ℕ} [NeZero n] {a m : ℝ}
variable {f g : ℕ → ℝ} {i N : ℕ}
variable {M : ℕ → ℝ}
open LatticeDag.BoundsSplit PairedWords
variable {D : Notes tr} {z : Constants}
open GoT
variable {τ : ℝ} {T : Finset (List (Fin 4))} {μ : Fin 4} {w : Word}

def Sample (tr : Trajectory) (i N : ℕ) (T : Finset (List (Fin 4))) (f : Test) (τ : ℝ) :=
  ∀ γ ∈ T, ∀ x, ‖profile γ f (tr.pos i N x)‖ ≤ τ

theorem site_count (tr : Trajectory) (i N : ℕ) :
    (Fintype.card (Site (tr.size i N)):ℝ) * (tr.a N)^4 = (tr.side i)^4 := by
  have h : (tr.size i N:ℝ) * tr.a N = tr.side i := tr.lattice_side i N
  rw [← h,mul_pow]
  congr 1
  simp [Site,Fintype.card_prod]
  ring

theorem bound_site_sum {B : ℝ} (tr : Trajectory) (i N : ℕ)
    (f : Site (tr.size i N) → ℝ) (h : ∀ x, f x ≤ tr.a N ^ 4 * B) :
    ∑ x, f x ≤ tr.side i ^ 4 * B := by
  apply (Finset.sum_le_sum (fun x _ => h x)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,site_count]

theorem bound_sample (R : Renormalization tr) (g : V ∈ Label.dim r)
    (p : 0 < M N) (b : M N ≤ 1) (U : Config (tr.size i N)) {φ : Test}
    (s : Sample tr i N (derivatives r) φ τ) (t : 0 ≤ τ) (x : Site (tr.size i N)) :
    weighted (M N) (order ((tr.a N ^ 4:ℂ) • (R.ren i N V).sum
      (fun γ P => profile γ φ (tr.pos i N x) • polyAt (tr.a N) U x P))) ≤
      tr.a N ^ 4 * (τ * fieldCap R i V r M N) := by
  rw [Finsupp.sum_of_support_subset _ (sampled_orders R g i N) _ (by simp),
    map_smul,weighted_scale,norm_pow,Complex.norm_real,Real.norm_of_nonneg (tr.a_pos N).le,
    map_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (weighted_sum _ _ _).trans
  rw [fieldCap,Finset.mul_sum]
  refine Finset.sum_le_sum fun γ h => ?_
  rw [map_smul,weighted_scale]
  exact mul_le_mul (s γ h x) (bound_ren R i N g p b U x γ) (weighted_pos _ _) t

#print axioms BoundaryWords.Sample
#print axioms BoundaryWords.site_count
#print axioms BoundaryWords.bound_site_sum
#print axioms BoundaryWords.bound_sample

end BoundaryWords
end
