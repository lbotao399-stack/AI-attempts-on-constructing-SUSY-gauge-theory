import PairedWords.PhysicalHeat

/-! A sufficient test against explicit heat readings. Only the physical diagonal and a relative difference are assumed. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {tr : Trajectory} {i N d : ℕ} {p q : Mark} {l : Word} {δ : ℝ}
variable {D : Notes tr}
open TwistedVacuum
variable {μ : Fin 4} {G : Set Label} {w w' : Word}
open scoped ComplexOrder
variable {k : ℕ} {W : Fin k → Word} {β u : ℝ}

def HeatApproximation (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word) : Prop :=
  (∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N in atTop, ∀ x, ‖rawMatrix D i N μ W x x‖ ≤ B * ‖denominatorA tr i N‖) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∃ β u m c : ℝ, 0 ≤ β ∧ 0 ≤ u ∧ 0 < c ∧
    ∀ x y, ‖originalRead (tr.β i N) (packet D i N μ (W x) (W y)) -
      (c : ℂ) * heatRead β u m (packet D i N μ (W x) (W y))‖ ≤ ε * ‖denominatorA tr i N‖

theorem heat_transfer (hd : 0 < δ) (hw : ∀ j, Strict tr i μ δ D.G (W j))
    (hl : ∀ᶠ N in atTop, ∀ j, LinkLaws D i N μ (W j)) (h : HeatApproximation D i μ W) :
    Comparison D i μ W := by
  obtain ⟨⟨B,hb,hb'⟩,hc⟩ := h
  refine ⟨_,tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun t => ⟨B+1,?_⟩⟩
  have hp : 0 < 1/((t:ℝ)+1) := by positivity
  have ht : 1/((t:ℝ)+1) ≤ 1 := by rw [div_le_iff₀ (by positivity : 0 < (t:ℝ)+1)]; simp
  filter_upwards [hb',hc _ hp,hl,heat_experiment D hd hw] with N hB hc' hL hE
  obtain ⟨β,u,m,c,hβ,hu,hc,hc'⟩ := hc'
  obtain ⟨E,he⟩ := hE hL _ hβ _ hu m
  let P : Plane tr i N μ k := ⟨E,c,hc⟩
  have close (x y : Fin k) :
      ‖rawMatrix D i N μ W x y - P.raw x y‖ ≤ 1/((t:ℝ)+1) * ‖denominatorA tr i N‖ := by
    rw [original_entry]
    simp only [P,Plane.raw,he]
    exact hc' x y
  refine ⟨P,fun x => ?_,fun x y => (close x y).trans ?_⟩
  · refine (norm_le_norm_add_norm_sub _ _).trans ((add_le_add (hB x) (close x x)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl ht) (norm_nonneg _)
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply le_add_of_nonneg_right
    unfold allowance
    positivity

#print axioms PairedWords.HeatApproximation
#print axioms PairedWords.heat_transfer

end PairedWords
end
