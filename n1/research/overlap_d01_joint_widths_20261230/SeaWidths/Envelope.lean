import SeaWidths.Collection

/-! A single sum of prices per site and color. This charge permits heterogeneous widths and arbitrarily many terms. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaWidths

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
    {ι κ : Type*} {T : Roster s.reference.geometry.n ι κ} {W : ℝ}
    {B r : ι → ℕ} {P : ι → ℝ}

def charge (T : Roster s.reference.geometry.n ι κ)
    (B r : ι → ℕ) (P : ι → ℝ) (d E : ℝ) : Prop :=
  ∀ k ∈ T.roots.image T.key, (∑ i ∈ T.roots.filter (fun i => T.key i = k),
    envelope (B i) (r i) (P i) d s.reference.spacing) ≤ E

variable {d E : ℝ}

theorem charge_bound (h : Collection s T B r P W)
    (h₁ : s.reference.spacing ≤ 1) (hd : (s.reference.geometry.n:ℝ)*s.reference.spacing ≤ d)
    (he : charge (s:=s) T B r P d E) (k) (hk : k ∈ T.roots.image T.key) :
    (∑ i ∈ T.roots.filter (fun i => T.key i = k), item s B r P i) ≤ E / s.reference.spacing := by
  apply (le_div_iff₀' s.reference.spacing_pos).mpr
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) (he k hk)
  intro i hi
  exact rescale s.reference.spacing_pos h₁ hd (h.positive i (Finset.mem_filter.mp hi).1) _ _

include hs in
theorem joint_price (h : Collection s T B r P W)
    (h₁ : s.reference.spacing ≤ 1) (hd : (s.reference.geometry.n:ℝ)*s.reference.spacing ≤ d)
    (he : charge (s:=s) T B r P d E) (hne : 0 ≤ E) :
    budget s (assembled T) ≤ W * E := by
  have ha := s.reference.spacing_pos
  refine (from_prices hs T.roots (comp_cont T) (fun i _ => comp_root T i)
    (item_bound hs h) (charge_bound h h₁ hd he) T.outer).trans ?_
  refine (mul_le_mul_of_nonneg_left h.weight (div_nonneg hne ha.le)).trans ?_
  rw [mul_left_comm, div_mul_cancel₀ _ ha.ne']

include hs in
theorem price_by_count (h : Collection s T B r P W) {M : ℕ}
    (hm : ∀ k ∈ T.roots.image T.key, (T.roots.filter (fun i => T.key i = k)).card ≤ M)
    (h₁ : s.reference.spacing ≤ 1) (hd : (s.reference.geometry.n:ℝ)*s.reference.spacing ≤ d)
    (he : ∀ i ∈ T.roots, envelope (B i) (r i) (P i) d s.reference.spacing ≤ E)
    (hne : 0 ≤ E) : budget s (assembled T) ≤ W * (M * E) :=
  joint_price hs h h₁ hd (from_count T.roots T.key hm hne he) (by positivity)

#print axioms XuGap.SeaWidths.charge
#print axioms XuGap.SeaWidths.charge_bound
#print axioms XuGap.SeaWidths.joint_price
#print axioms XuGap.SeaWidths.price_by_count

end XuGap.SeaWidths
