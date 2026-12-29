import D4Bridge.MarginalBudget
import RawOrder

/-! Ordered selection can start with the selected fine subsequence. The same readings determine both the compensated prices and the endpoint estimate. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open XuGap.MagneticGrid XuGap.MagneticFock947
open XuGap.MagneticMixedDerivatives947 (MagCoord)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {S : MagneticScales} {p : PatchChoice} {W R J r C a e d : ℝ}
    {A : Boxes S} {l : ℕ → ℕ}
    {v : Chosen p S C a r J R e} {w : VacuumTime S C a r W}
    {f g : MagCoord → ℝ}

theorem ordered_from_fine (h : Admissible v w d A l) {φ : ℕ → ℕ} (q : StrictMono φ) :
    ∃ L : OrderedBoxes v w d A l, ∃ η : ℕ → ℕ, StrictMono η ∧ L.φ = φ ∘ η := by
  have hi (i : ℕ) : ∀ᶠ j in atTop, readings (A.fixed (l i) (φ j)) (3^p.j) ∈ prices v d := by
    filter_upwards [q.tendsto_atTop.eventually (h.holds i)] with j hj
    exact (compensated_margins hj).2.2
  obtain ⟨u,y,η,ψ,hη,hψ,inn,out⟩ := ordered_selection
    (fun i j => readings (A.fixed (l i) (φ j)) (3^p.j)) _ (prices_closed v d) hi
  exact ⟨⟨h,φ ∘ η,ψ,q.comp hη,hψ,u,y,inn,out⟩,η,hη,rfl⟩

theorem ordered_weights (h : Admissible v w d A l) {φ : ℕ → ℕ} (q : StrictMono φ)
    {c : ℝ} (bound : ∀ᶠ i in atTop, ∀ᶠ k in atTop,
      c ≤ commonWeight (A.fixed (l i) (φ k)) f g) :
    ∃ L : OrderedBoxes v w d A l,
      (∃ η : ℕ → ℕ, StrictMono η ∧ L.φ = φ ∘ η) ∧
      ∀ᶠ t in inOrder, c ≤ commonWeight (L.stage t) f g := by
  obtain ⟨L,η,hη,eq⟩ := ordered_from_fine h q
  refine ⟨L,⟨η,hη,eq⟩,Filter.eventually_curry_iff.mpr ?_⟩
  filter_upwards [L.large.tendsto_atTop.eventually bound] with i hi
  simp only [OrderedBoxes.stage,eq,Function.comp_apply]
  exact hη.tendsto_atTop.eventually hi

#print axioms XuGap.NativeSchwartz.ordered_from_fine
#print axioms XuGap.NativeSchwartz.ordered_weights
end XuGap.NativeSchwartz
