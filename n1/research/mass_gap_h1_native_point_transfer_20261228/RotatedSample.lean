import D4Bridge.ObservedWard
import D4Bridge.RotationTable
import D4Bridge.ShellBasis

/-! Reconstruct the rotation and charge limits from finitely many asymptotic comparisons. Apply the rotations to the original expansion only. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {G E T X : Type} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup T] [NormedSpace ℂ T] [AddCommGroup X] [Module ℂ X]
    (R : NeutralRing G E T X)
variable {I J : Type} [FiniteDimensional ℂ T]
    {P : Separated I E} {Q : Separated J T} (S : RotationRule R)
    (M : MovingProbes P (atTop : Filter ℝ)) (N : MovingProbes Q (atTop : Filter ℝ))

def comparisonRows (move : J → I) : Finset I :=
  probeList P ∪ (probeList Q).image move

theorem comparison_count (move : J → I) :
    (comparisonRows (P := P) (Q := Q) move).card ≤ Module.finrank ℂ E + Module.finrank ℂ T :=
  (Finset.card_union_le _ _).trans
    (Nat.add_le_add (probeList_card P) (Finset.card_image_le.trans (probeList_card Q)))

def rotationChecks (move : J → I) (a : Fin S.n → I → ℝ → ℂ)
    (u : Fin S.n → ℝ → E) (D : ℝ → E) : Prop :=
  (∀ g, ∀ i ∈ probeList P, Tendsto (fun t => a g i t - M.read t i (u g t)) atTop (𝓝 0)) ∧
  (∀ g, ∀ i ∈ comparisonRows (P := P) (Q := Q) move,
    Tendsto (fun t => a g i t - M.read t i (R.act (S.nodes g) (D t))) atTop (𝓝 0)) ∧
  (∀ j ∈ probeList Q, ∀ k, ∀ᶠ t in atTop,
    N.read t j (R.q (Module.finBasis ℂ E k)) = -M.read t (move j) (Module.finBasis ℂ E k)) ∧
  (∀ g, ∀ j ∈ probeList Q, Tendsto (a g (move j)) atTop (𝓝 0))

theorem sampled_limits {move : J → I} {a : Fin S.n → I → ℝ → ℂ}
    {u : Fin S.n → ℝ → E} {D : ℝ → E} (h : rotationChecks R S M N move a u D) :
    (∀ g, Tendsto (fun t => u g t - R.act (S.nodes g) (D t)) atTop (𝓝 0)) ∧
    (∀ g, Tendsto (fun t => R.q (R.act (S.nodes g) (D t))) atTop (𝓝 0)) := by
  obtain ⟨hu,hv,hw,hc⟩ := h
  refine ⟨fun g => moving_equal M (hu g) (fun i hi => hv g i (Finset.mem_union_left _ hi)),?_⟩
  intro g
  exact moving_closed M N R.q move hw (a := a g)
    (fun j hj => hv g (move j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))) (hc g)

#print axioms XuGap.NativeSchwartz.comparisonRows
#print axioms XuGap.NativeSchwartz.comparison_count
#print axioms XuGap.NativeSchwartz.rotationChecks
#print axioms XuGap.NativeSchwartz.sampled_limits
end XuGap.NativeSchwartz
