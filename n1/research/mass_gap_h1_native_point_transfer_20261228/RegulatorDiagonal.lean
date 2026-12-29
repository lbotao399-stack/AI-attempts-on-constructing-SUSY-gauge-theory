import D4Bridge.RegulatorRows
import D4Bridge.PeriodErrors

/-! Select one increasing fine cutoff for the first n periods simultaneously. Each fixed row then retains a bound on every later fine subsequence. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ω : Type*} [MeasurableSpace Ω]
    (w : ℕ → ℕ → Ω → ℝ≥0∞) (mw : ∀ i k, Measurable (w i k))

omit [MeasurableSpace Ω] in
theorem cutoff_for_prefix {x : Ω} {z : RowSample} (e : z.1 = regulatorRecord w x)
    (h : compatibleRows z) {B : ℝ} (hB : 0 < B)
    {p : ℕ → ℕ} (good : ∀ i, z.2 (p i) < ENNReal.ofReal B) (n : ℕ) :
    ∃ᶠ k : ℕ in atTop, ∀ i ≤ n, w (p i) k x < ENNReal.ofReal B := by
  rw [frequently_atTop]
  intro N
  let I := (Finset.range (n+1)).image p
  have u : I.sup z.2 < ENNReal.ofReal B := by
    apply (Finset.sup_lt_iff (ENNReal.ofReal_pos.mpr hB)).mpr
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact good i
  have y := (h (I,N)).trans_lt u
  rw [e] at y
  change (⨅ k : ℕ, I.sup (fun i => w i (N+k) x)) < ENNReal.ofReal B at y
  obtain ⟨k,hk⟩ := iInf_lt_iff.mp y
  refine ⟨N+k,Nat.le_add_right _ _,fun i hi => ?_⟩
  exact lt_of_le_of_lt (Finset.le_sup (f := fun j => w j (N+k) x)
    (Finset.mem_image_of_mem p (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))) hk

include mw in
theorem common_regulators (μ : Measure Ω) [IsFiniteMeasure μ] (C : ℝ≥0∞) (hC : C ≠ ∞)
    (cost : ∀ i, ∀ᶠ k in atTop, (∫⁻ x, w i k x ∂μ) ≤ C) :
    ∀ᵐ x ∂μ, ∃ B : ℝ, 0 < B ∧ ∃ p φ : ℕ → ℕ, StrictMono p ∧ StrictMono φ ∧
      ∀ i k, i ≤ k → w (p i) (φ k) x < ENNReal.ofReal B := by
  filter_upwards [admissible_row_record w mw μ C hC cost] with x hx
  obtain ⟨z,e,h,B,hB,p,hp,good⟩ := hx
  obtain ⟨φ,mono,all⟩ := extraction_forall_of_frequently (cutoff_for_prefix w e h hB good)
  exact ⟨B,hB,p,φ,hp,mono,fun i k u => all k i u⟩

#print axioms XuGap.NativeSchwartz.cutoff_for_prefix
#print axioms XuGap.NativeSchwartz.common_regulators
end XuGap.NativeSchwartz
