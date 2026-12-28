import XuGap.ReadSupport

/-!
# The inward products need no gain at low energy

For fixed nonzero radius it suffices to estimate a homogeneous
point by the norm at cutoff one. In particular the scalar in the
inward integral may have a nonzero vacuum expectation.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {x : Spatial} {u z : WeylPair} {s a d b : V} {c : ℝ}
    (C : MultipletChart Z F)
variable {C} {p : Bool} {v w : V} {r R : ℝ}

theorem MultipletChart.HasParity.bounded (d : C.HasParity p v) :
    LowComponent C p v 0 := by
  refine ⟨d,le_rfl,‖C.full v 1‖,fun c hc hh => ?_⟩
  have h := C.coherent v physicalUnit hc hh
  simp only [MultipletChart.scaledPoint,physicalUnit,mul_one] at h
  rw [Real.rpow_zero,mul_one,← h]
  exact block_norm _ _ _ (J.cut_band _).contraction (J.cut_band _).contraction

theorem LowComponent.short {Δ : ℝ} (d : LowComponent C p v Δ)
    (hr : 1+columnBump.rOut ≤ R) :
    ShortSupport Z physicalUnit R p (C.full v) := by
  have h := (d.uniform zero_lt_one).short_support hr physicalUnit
  apply h.congr
  intro c _
  simp [magnify,physicalUnit]

theorem MultipletChart.HasParity.short (d : C.HasParity false v) (hu : spinRay u 0 = 1)
    (hr : 1+columnBump.rOut ≤ R) :
    InnerSupport Z physicalUnit R u (C.full v) := by
  constructor
  · apply ((d.bounded.left hu).short hr).congr
    intro c hc
    simp only [variationSlice,ContinuumSector.columnQ,rootScale,physicalUnit,
      inv_one,Real.sqrt_one,Complex.ofReal_one,one_smul,mul_one,C.polar_Q d.1 u hc.le]
  apply ((d.bounded.right hu).short hr).congr
  intro c hc
  simp only [variationSlice,ContinuumSector.columnBar,rootScale,physicalUnit,inv_one,
    Real.sqrt_one,Complex.ofReal_one,one_smul,mul_one,C.polar_bar d.1 _ hc.le,starRingEnd_self_apply]

theorem MultipletChart.HasParity.short_pair (d : C.HasParity p v) (a : C.HasParity p w)
    (hu : spinRay u 0 = 1) (hx : x ≠ 0) (hr : 0 < r) (hh : r ≤ 1) :
    InnerSupport Z physicalUnit (1+‖x‖+columnBump.rOut) u
      (C.linePair physicalUnit x (-x) v w r) := by
  have hy : r • x ≠ 0 := smul_ne_zero hr.ne' hx
  have h := d.bounded.pair_inner hu a.bounded hy
  have ht : ‖r • x‖ ≤ ‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hh
  refine (h.short_support (add_le_add_right (add_le_add_left ht 1) _) physicalUnit).congr ?_
  intro c _
  simp [MultipletChart.scaledPair,magnify,physicalUnit,MultipletChart.linePair,smul_neg]

#print axioms XuGap.MultipletChart.HasParity.bounded
#print axioms XuGap.LowComponent.short
#print axioms XuGap.MultipletChart.HasParity.short
#print axioms XuGap.MultipletChart.HasParity.short_pair

end XuGap
