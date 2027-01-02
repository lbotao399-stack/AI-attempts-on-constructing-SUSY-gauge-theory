import SourceWeights.Reserve

/-! Multiply one entry of the truncated signed sum by its physical target at the other anchor. A missing path leaves the identically zero function and needs no estimate on the target. -/
namespace XuGap.SourceWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau Jet)
open PatchGap (rot adj coord)
open TreeSlice (travel)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P : ℕ} {x : E} {t D A B W α ρ : ℝ} {f g : E → ℝ}
    {m n l : ℕ} [NeZero m] [NeZero n] [NeZero l] {u v : E → SU2}
    {U : E → Config n} {z : Site n} {p : List Step}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open AxialCopies (center cell copied)
open HeldChart (left)
open LocalRows (tau_nn tau_move)
variable {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {V : Config m}
    {o : ActualNativeFaceSelectorBall851.Site m} (hw : 0 ≤ W) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)

variable {loc : Site n → Site m} (proj : Projects loc) (vel : Carries N x t D P o loc U)
    {y : Site m} {r : ℕ}

open WindowJets (marked)
open WickJets (priced)
variable {a : Lift n} {cut : ℕ} {b : Site m} (hρ : 0 < ρ)

variable {list : List (Lift n)} (fit : ∀ a ∈ list, a.fits loc y b)
    (hb : 0 ≤ B) (i j : Fin 3)

def acts (list : List (Lift n)) (cut : ℕ) := ∃ a ∈ list, a.length ≤ cut

theorem absent (h : ¬ acts list cut) (i j : Fin 3) (V : Config n) : value list cut i j V = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  exact if_neg (fun u => h ⟨_,list.get_mem k,u⟩)

include proj fit in
theorem range (h : acts list cut) : nativeSupDist (anchor y) (anchor b) ≤ cut := by
  obtain ⟨a,h,k⟩ := h
  exact (Lift.dist proj _ (fit _ h)).trans k

include ht lt hd proj vel hρ fit hb in
theorem linear (h : acts list cut → marked N x t (B*tau P o b) A f)
    (ha : 0 ≤ A) :
    marked N x t ((rotation N*D+B)*tau P o y) (weight N P ρ y b list cut * A)
      (fun v => value list cut i j (U v) * f v) := by
  by_cases h0 : acts list cut
  · have m := (sum_price ht lt hd proj vel hρ fit cut i j).mul (relocate ht hb (h h0) y)
    rwa [add_mul,weight,mul_assoc _ (shiftCost _ _ _ _)]
  simp only [absent h0,zero_mul]
  exact WindowJets.fixed _ (by rw [norm_zero]; exact mul_nonneg (weight_nn hρ _ _ _ _ _ _) ha)
    ht (mul_nonneg (add_nonneg (mul_nonneg (zero_le_one.trans (rotation_one N)) hd) hb) tau_nn)

include ht lt hd proj vel hρ fit hb in
theorem source (h : acts list cut → priced N x (B*tau P o b) A f)
    (ha : 0 ≤ A) :
    priced N x ((rotation N*D+B)*tau P o y) (weight N P ρ y b list cut * A)
      (fun v => value list cut i j (U v) * f v) := by
  by_cases h0 : acts list cut
  · have m := KernelJets.multiply (sum_price ht lt hd proj vel hρ fit cut i j).plain
      (relocate_source hb (h h0) y)
    rwa [add_mul,weight,mul_assoc _ (shiftCost _ _ _ _)]
  simp only [absent h0,zero_mul]
  exact (WindowJets.fixed _ (by rw [norm_zero]; exact mul_nonneg (weight_nn hρ _ _ _ _ _ _) ha)
    ht (mul_nonneg (add_nonneg (mul_nonneg (zero_le_one.trans (rotation_one N)) hd) hb) tau_nn)).plain

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.acts
#print axioms XuGap.SourceWeights.absent
#print axioms XuGap.SourceWeights.range
#print axioms XuGap.SourceWeights.linear
#print axioms XuGap.SourceWeights.source
