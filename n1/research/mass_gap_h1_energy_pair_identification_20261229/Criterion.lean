import EnergyPair.Control
import EnergyPair.WordGram

/-!
# Exact criterion for a common weighted remainder at all positive real cuts
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.EnergyPair

set_option maxHeartbeats 700000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)
    {A : ℕ → CoreField J.resolution.smooth} {k m : ℕ} {K b : ℝ}
    {P : ℝ → H →L[ℂ] H} {a : V} {R : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem undo_heat (J : JointSpectrum H) (m : ℕ) (c : ℝ) (u : H) :
    J.read (undoBuffer c) (J.damp m (heat J m u)) = J.cut c u := by
  change (J.read (undoBuffer c) * (J.damp m * heat J m)) u = _
  have e : J.read (undoBuffer c) * J.buffer = J.buffer * J.read (undoBuffer c) :=
    (J.borel_commute (undoBuffer_bounded c) bufferSymbol_bounded).eq
  rw [reverse_damping, e, J.buffer_undo]

theorem filtered_residual (g : ∀ n, SliceGrowth ((A n).corner physicalUnit) k K)
    (lim : ∀ c, Tendsto (fun n => (A n).corner physicalUnit c) atTop (𝓝 (P c)))
    (a : V) (m : ℕ) {c : ℝ} (hc : 0 < c) (x y : H) :
    ⟪x,compressed (J.cut c) (heatLimit J P - originRead C a) y⟫_ℂ =
      ⟪heat J m x,J.lower m (P c - C.full a c) (heat J m y)⟫_ℂ := by
  calc
    _ = ⟪J.cut c x,(heatLimit J P - originRead C a) (J.cut c y)⟫_ℂ :=
      ((J.cut_band c).hermitian x _).symm
    _ = _ := by
      rw [← undo_heat J m c x,← undo_heat J m c y,ContinuousLinearMap.sub_apply,
        inner_sub_right,origin_entry,recover_corner g lim,J.buffered_cut,J.buffered_cut,
        ← origin_cut C a hc,J.lower_eq,ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.mul_apply,← damp_hermitian,ContinuousLinearMap.sub_apply,inner_sub_right]

theorem residual_limit (g : ∀ n, SliceGrowth ((A n).corner physicalUnit) k K)
    (lim : ∀ c, Tendsto (fun n => (A n).corner physicalUnit c) atTop (𝓝 (P c)))
    (h : ∀ c, 0 < c → P c - C.full a c = J.restore m R c) (x y : H) :
    ⟪x,heatLimit J P y⟫_ℂ - C.point a (J.buffered x) (J.buffered y) =
      ⟪heat J m x,R (heat J m y)⟫_ℂ := by
  rw [← origin_entry,← inner_sub_right,← ContinuousLinearMap.sub_apply]
  apply tendsto_nhds_unique (J.cut_inner _ x y)
  refine (J.cut_inner R (heat J m x) (heat J m y)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hc : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [filtered_residual C g lim a m hc,h _ hc,J.lower_restore _ _ hc]

theorem measured_criterion (g : ∀ n, SliceGrowth ((A n).corner physicalUnit) k K)
    (lim : ∀ c, Tendsto (fun n => (A n).corner physicalUnit c) atTop (𝓝 (P c)))
    {M : Mat ι} (value : ∀ l r, Tendsto (fun n =>
      ⟪(J.buffered (Z.euclideanWord l) : H),
        ((A n).act (J.buffered (Z.euclideanWord r)) : H)⟫_ℂ) atTop (𝓝 (M l r)))
    (a : V) (m : ℕ) (b : ℝ) :
    matrixBound (gram Z) M (C.label false a) (C.label true a) m b ↔
      ∃! R : H →L[ℂ] H, ‖R‖ ≤ b ∧ ∀ c, 0 < c → P c - C.full a c = J.restore m R c := by
  have p (l r) : M l r = ⟪Z.euclideanWord l,heatLimit J P (Z.euclideanWord r)⟫_ℂ := by
    apply tendsto_nhds_unique (value l r)
    exact (entry_limit (product_limit g lim) _ _).congr'
      (Eventually.of_forall fun n => product_entry J (A n) _ _)
  rw [matrix_criterion C p]
  constructor
  · rintro ⟨hb,test⟩
    apply common_kernel C g lim
    refine ⟨hb,?_⟩
    intro x hx y hy
    refine ⟨_,?_,test x hx y hy⟩
    exact (entry_limit (product_limit g lim) _ _).congr'
      (Eventually.of_forall fun n => product_entry J (A n) _ _)
  · rintro ⟨R,⟨hb,h⟩,_⟩
    refine ⟨(norm_nonneg _).trans hb,?_⟩
    intro x _ y _
    rw [residual_limit C g lim h]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (R.le_of_opNorm_le hb _) (norm_nonneg _))

#print axioms XuGap.EnergyPair.undo_heat
#print axioms XuGap.EnergyPair.filtered_residual
#print axioms XuGap.EnergyPair.residual_limit
#print axioms XuGap.EnergyPair.measured_criterion

end XuGap.EnergyPair
