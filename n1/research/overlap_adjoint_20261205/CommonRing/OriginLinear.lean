import CommonRing.OriginMatrix

/-! Recover linear smearing from linearity of origin entries. No upper bound uniform in the field label is required. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 2000000

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ (Bool × W))
local notation "D" => J.resolution.smooth

structure MatrixLabels : Prop where
  linear : ∀ p j k u v, ∃ l : W →ₗ[ℂ] ℂ,
    ∀ w, originMatrix Z (p,w) j k u v = l w
  detect : ∀ w, (∀ p j k u v, originMatrix Z (p,w) j k u v = 0) → w = 0

variable {Z} (h : MatrixLabels Z)

include h in
theorem MatrixLabels.add (p : Bool) (a b : W) (x : Momentum) (u v : D) :
    (Z.fields.form (p,a+b)).read x u v =
    (Z.fields.form (p,a)).read x u v + (Z.fields.form (p,b)).read x u v := by
  rw [← Z.read_origin (p,a+b) x,← Z.read_origin (p,a) x,← Z.read_origin (p,b) x]
  apply tendsto_nhds_unique (matrix_limit Z _ _ _)
  apply ((matrix_limit Z _ _ _).add (matrix_limit Z _ _ _)).congr
  intro n
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨l,hl⟩ := h.linear p j k (J.translate (-x) u) (J.translate (-x) v)
  rw [hl,hl,hl,map_add]

include h in
theorem MatrixLabels.smul (p : Bool) (c : ℂ) (a : W) (x : Momentum) (u v : D) :
    (Z.fields.form (p,c • a)).read x u v = c * (Z.fields.form (p,a)).read x u v := by
  rw [← Z.read_origin (p,c • a) x,← Z.read_origin (p,a) x]
  apply tendsto_nhds_unique (matrix_limit Z _ _ _)
  apply ((matrix_limit Z _ _ _).const_mul c).congr
  intro n
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨l,hl⟩ := h.linear p j k (J.translate (-x) u) (J.translate (-x) v)
  rw [hl,hl,map_smul,smul_eq_mul]

def MatrixLabels.smear (h : MatrixLabels Z) (f : OriginalRealCompactTest) (p : Bool) :
    W →ₗ[ℂ] Module.End ℂ (D) where
  toFun w := (Z.fields.smear (p,w) f.val).act
  map_add' a b := by
    apply core_operator_ext
    intro u v
    rw [LinearMap.add_apply,Submodule.coe_add,inner_add_right,Z.fields.sample _ _ f.property.1,
      Z.fields.sample _ _ f.property.1,Z.fields.sample _ _ f.property.1,
      ← integral_add (Z.sample_integrable _ _ f.property.1 u v) (Z.sample_integrable _ _ f.property.1 u v)]
    apply integral_congr_ae
    filter_upwards with x
    rw [h.add,mul_add]
  map_smul' c a := by
    apply core_operator_ext
    intro u v
    rw [LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right,Z.fields.sample _ _ f.property.1,
      Z.fields.sample _ _ f.property.1,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [h.smul,RingHom.id_apply,mul_left_comm]

theorem MatrixLabels.injective (h : MatrixLabels Z) (w : W)
    (hw : ∀ f p, h.smear f p w = 0) : w = 0 :=
  h.detect w fun p => matrix_of_zero Z (p,w) (fun f => hw f p)

#print axioms XuGap.NativeSchwartz.MatrixLabels
#print axioms XuGap.NativeSchwartz.MatrixLabels.add
#print axioms XuGap.NativeSchwartz.MatrixLabels.smul
#print axioms XuGap.NativeSchwartz.MatrixLabels.smear
#print axioms XuGap.NativeSchwartz.MatrixLabels.injective
end XuGap.NativeSchwartz
