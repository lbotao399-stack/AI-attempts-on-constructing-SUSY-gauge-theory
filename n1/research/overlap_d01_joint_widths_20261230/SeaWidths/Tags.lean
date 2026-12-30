import SeaWidths.Rate

/-! Labels within a width and output slots within a width are two distinct counting questions. -/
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
variable {f w : Family s} {A p E d H : ℝ} {L : ℕ}

variable {δ : Type*} (tag : ι → δ) (J : Finset δ)

def distinct {n : ℕ} [NeZero n] (T : Roster n ι κ) : Prop :=
  (∀ i ∈ T.roots, tag i ∈ J) ∧
  (∀ i ∈ T.roots, ∀ k ∈ T.roots, T.key i = T.key k → tag i = tag k → i = k) ∧
  (∀ i ∈ indices T, ∀ k ∈ indices T, outputKey T i = outputKey T k →
      tag i.1 = tag k.1 → i = k)

theorem disjoint_budget {n : ℕ} [NeZero n] {T : Roster n ι κ}
    (ht : distinct tag J T) : overlap T J.card := by
  refine covered (fun i => tag i.1) J ?_ ht.2.2
  intro i hi
  exact ht.1 i.1 (Finset.mem_sigma.mp hi).1

def prefactor (b r : ℕ) (p d : ℝ) : ℝ :=
  (b:ℝ)*p*((4*(r:ℝ)+1)^4 + d^4)

theorem tag_charge (ht : distinct tag J T)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hb : ∀ i ∈ T.roots, prefactor (B i) (r i) (P i) d ≤ Q) :
    charge (s:=s) T B r P d ((J.card * Q) * rate s.reference.spacing) := by
  have ha := s.reference.spacing_pos
  have hr : 0 ≤ rate s.reference.spacing := by unfold rate; positivity
  rw [mul_assoc]
  apply from_count T.roots T.key
    (fun a _ => key_count tag J ht.1 ht.2.1 a) (mul_nonneg hQ hr)
  exact fun i hi => mul_le_mul_of_nonneg_right (hb i hi) hr

#print axioms XuGap.SeaWidths.distinct
#print axioms XuGap.SeaWidths.disjoint_budget
#print axioms XuGap.SeaWidths.prefactor
#print axioms XuGap.SeaWidths.tag_charge

end XuGap.SeaWidths
