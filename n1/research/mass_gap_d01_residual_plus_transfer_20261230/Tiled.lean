import MassLift.LocalPrice

/-! Translate a finite family of pieces, with one cutoff for all profiles. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}
variable {z : Scalar}

def followsGrid (D : Notes tr) (i : ℕ) : Prop :=
  ∀ V ∈ D.G, ∀ (δ : ℝ) (q : Fin 4 → ℤ), 0 < δ → ∀ᶠ N in atTop, ∀ f : Test,
    Inside tr i δ [(V,f)] → Inside tr i δ [shiftM (gridVec D q) (V,f)] →
      D.z i N V (shiftT (gridVec D q) f) = D.z i N V f

def returned (D : Notes tr) (V : Label) (i N : ℕ) (δ : ℝ) (S : Finset (Fin 4 → ℤ)) : Prop :=
  ∀ q ∈ S, ∀ f : Test, Inside tr i δ [(V,f)] →
    Inside tr i δ [shiftM (gridVec D (-q)) (V,f)] →
      D.z i N V (shiftT (gridVec D (-q)) f) = D.z i N V f

theorem returned_all {A : Finset Label} (hA : ∀ V ∈ A, V ∈ D.G)
    {i : ℕ} (h : followsGrid D i) {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Fin 4 → ℤ)) :
    ∀ᶠ N in atTop, ∀ V ∈ A, returned D V i N δ S :=
  (eventually_all_finset _).2 fun V hV =>
    (eventually_all_finset _).2 fun q _ => h V (hA _ hV) δ (-q) hδ

theorem tile_budget {i N r : ℕ} {δ K : ℝ} (ha : 0 < D.a₀)
    (hs : D.a₀ ≤ tr.side i) (hm : 2 * D.a₀ ≤ tr.side i / 2 - δ)
    (hδ : 0 < δ) (hK : 0 ≤ K) {V : Label} {f : Test}
    (hf : UnitTest r f) (hin : Inside tr i δ [(V,f)])
    {E : Test →ₗ[ℂ] ℂ} (he : ∀ g, E g = z i N V g - D.z i N V g)
    (b : ∀ g : Test, tsupport g ⊆ Metric.closedBall 0 (2*D.a₀) →
        UnitTest r g → ‖z i N V g - D.z i N V g‖ ≤ K) :
    let M := latticeSize D.a₀ (tr.side i)
    let S := (tiles M).image (offset M)
    returned D V i N δ S → returned (reset D z) V i N δ S →
    ‖E f‖ ≤ ((6 / D.a₀)^4 * (cutBound ha r * K)) * tr.side i ^ 4 := by
  intro M S h h'
  have shift (q : Fin 4 → ℤ) (hq : q ∈ S) :
      ‖E (cut ha (gridVec D q) f)‖ ≤ cutBound ha r * K := by
    let g := cut ha (gridVec D q) f
    have hin' := cut_inside ha hin q
    have ret := return_inside (V := V) (f := f) ha hm q
    have eq : E (shiftT (-gridVec D q) g) = E g := by
      rw [← grid_neg, he, he]
      exact congrArg₂ (· - ·) (h' q hq g hin' ret) (h q hq g hin' ret)
    rw [← show E (shiftT (-gridVec D q) g) = E (cut ha (gridVec D q) f) from eq]
    exact linear_rescale (fun w hw hu => by rw [he]; exact b w hw hu) ha _ hf
  have hh : 0 ≤ cutBound ha r * K := mul_nonneg (cut_pos ha _).le hK
  calc
    _ = ‖∑ n ∈ tiles M, E (cut ha (gridVec D (offset M n)) f)‖ := by
      rw [← map_sum]
      exact congrArg (fun w => ‖E w‖) (assemble ha hδ hin)
    _ ≤ ∑ _n ∈ tiles M, cutBound ha r * K :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ hn =>
        shift _ (Finset.mem_image_of_mem _ hn))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_right_comm ((6 / D.a₀)^4)]
      exact mul_le_mul_of_nonneg_right (tiles_card ha hs) hh

#print axioms MassLift.followsGrid
#print axioms MassLift.returned
#print axioms MassLift.returned_all
#print axioms MassLift.tile_budget

end MassLift
end
