import Su2Fine.JointAction
import Su2Joint.Initial
import Su2Block.Physical

/-! Every physical fiber point is covered. At vanishing gauge weight the complete polynomial reads zero. Otherwise the bound and skew identities apply to the coefficient of the original joint action. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

theorem dimensions (U : Config (n*3)) :
    Function.Surjective (average U).mulVec ∧
    Fintype.card (Slot n) = 12 * n^4 ∧
    Fintype.card (Slot (n*3)) = 81 * Fintype.card (Slot n) := by
  constructor
  · intro v
    exact ⟨(average U)ᴴ *ᵥ v,by rw [Matrix.mulVec_mulVec,average_orthogonal,Matrix.one_mulVec]⟩
  rw [Fintype.card_congr (slotOrder n),Fintype.card_congr (slotOrder (n*3)),Fintype.card_fin,
    Fintype.card_fin,slotCount_eq,slotCount_eq]
  exact ⟨rfl,by ring⟩

variable [NeZero n] {β : ℝ} {U : Config (n*3)}

theorem full_skew (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m : ℝ) :
    (charge * lifted U m)ᵀ = -(charge * lifted U m) := by
  have hr : (majoranaMatrix U m)ᵀ = -(majoranaMatrix U m) := by
    ext i j
    have he := bg_skew_majorana β U m (as_background h) (slotOrder _ i) (slotOrder _ j)
    simpa only [orderedMatrix,Equiv.symm_apply_apply,Matrix.transpose_apply,Matrix.neg_apply] using he
  rw [lifted_precision,Matrix.transpose_add,hr,Matrix.transpose_smul,Matrix.transpose_mul,
    Matrix.transpose_mul,Matrix.transpose_transpose,contact_transpose,Matrix.neg_mul,
    Matrix.mul_neg,← Matrix.mul_assoc,smul_neg,neg_add]

theorem accretive (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) {m : ℝ} (hm : 0 ≤ m)
    (v : Test (Slot (n*3))) : len v^2 / 10000 ≤ form (lifted U m) v := by
  rw [div_le_iff₀' (by norm_num : (0:ℝ)<10000)]
  exact lift_lower h hm _ (cell_bound h _)

omit [NeZero n] in
theorem all_fibers (r : FixedRegulator) {m : ℝ} (hm : 0 ≤ m)
    (V : r.gaugeConfig) (w : Block.Fiber r.geometry.n) :
    let X := rebuild V w
    path X = V ∧
    ((gaugeDensity r.beta X = 0 ∧ Joint.initial (fineRegulator r) m X = 0 ∧
        ∀ p, (Joint.actual (fineRegulator r) m).physical.read X p = 0) ∨
     (gaugeDensity r.beta X ≠ 0 ∧ (charge * lifted X m)ᵀ = -(charge * lifted X m) ∧
      ∀ A ∈ ({lifted X m, charge * lifted X m} : Set (Op (r.geometry.n*3))),
       IsUnit A ∧ IsUnit (star A) ∧ ‖A⁻¹‖ ≤ 10000 ∧ ‖(star A)⁻¹‖ ≤ 10000)) := by
  dsimp only
  refine ⟨rebuild_path _ _,?_⟩
  by_cases hz : gaugeDensity r.beta (rebuild V w) = 0
  · left
    refine ⟨hz,?_,?_⟩
    · simp only [Joint.initial,show (fineRegulator r).beta = r.beta from rfl,
        hz,Complex.ofReal_zero,zero_mul,zero_smul]
    intro p
    rw [Joint.exact_read,show (fineRegulator r).beta = r.beta from rfl,hz,
      Complex.ofReal_zero,zero_mul]
  have ha : rebuild V w ∈ closure {X | gaugeDensity r.beta X ≠ 0} := subset_closure hz
  exact Or.inr ⟨hz,full_skew ha _,all_admitted ha hm⟩

end XuGap.Su2Construction.Fine
end
