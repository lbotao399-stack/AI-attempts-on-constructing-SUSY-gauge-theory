import XuGap.OffsetTransfer
import XuGap.SimpleRoot

/-!
# The root and its inverse on compact transfer tests

Both phase shifts are evaluated at separation one. Local division
is performed on the test side before applying a matrix element.
-/

open MeasureTheory Real

open scoped InnerProductSpace SchwartzMap ContDiff ENat

noncomputable section

namespace XuGap

theorem unit_phases (v : ℂ) (w k : Momentum) :
    rootFactor v ⟪k,w⟫_ℝ =
      v * (offsetPhase ((1/2:ℝ) • w) k + offsetPhase (-((1/2:ℝ) • w)) k) := by
  simp only [rootFactor, offsetPhase, inner_neg_right, real_inner_smul_right,
    Complex.ofReal_neg]
  rw [show (1/2:ℝ) * ⟪k,w⟫_ℝ = ⟪k,w⟫_ℝ / 2 by ring]

def CompactTransfer.root (g : CompactTransfer) (v : ℂ) (w : Momentum) : CompactTransfer where
  f k := rootFactor v ⟪k,w⟫_ℝ * g.f k
  compact := g.compact.mul_left
  smooth := by
    simp_rw [unit_phases]
    exact (contDiff_const.mul ((offsetPhase_smooth _).add (offsetPhase_smooth _))).mul g.smooth

theorem CompactTransfer.root_test (g : CompactTransfer) (v : ℂ) (w : Momentum) :
    (g.root v w).test =
      v • ((g.shift ((1/2:ℝ) • w)).test + (g.shift (-((1/2:ℝ) • w))).test) := by
  ext k
  change rootFactor v ⟪k,w⟫_ℝ * g.f k =
    v * (offsetPhase _ k * g.f k + offsetPhase _ k * g.f k)
  rw [unit_phases, mul_assoc, add_mul]

theorem CompactTransfer.divide (g : CompactTransfer) {v : ℂ} (hv : v ≠ 0) (w : Momentum)
    (hw : ∀ k ∈ tsupport g.f, |⟪k,w⟫_ℝ| ≤ 1) :
    ∃ d : CompactTransfer, tsupport d.f ⊆ tsupport g.f ∧
      (∀ k, d.f k = g.f k * (rootFactor v ⟪k,w⟫_ℝ)⁻¹) ∧ d.root v w = g := by
  let f := fun k => g.f k * (rootFactor v ⟪k,w⟫_ℝ)⁻¹
  have hs : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro k
    by_cases hk : k ∈ tsupport g.f
    · have h : ContDiff ℝ ∞ (fun x : Momentum => ⟪x,w⟫_ℝ) := contDiff_id.inner ℝ contDiff_const
      have hi := (root_smooth hv (hw k hk)).comp k (h.contDiffAt (x := k))
      exact g.smooth.contDiffAt.mul hi
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport g.f).isOpen_compl.mem_nhds hk] with x hx
      have hz : g.f x = 0 := Classical.byContradiction fun hne =>
        hx (subset_closure (s := Function.support g.f) hne)
      simp [f, hz]
  refine ⟨⟨f, hs, g.compact.mul_right⟩, tsupport_mul_subset_left, fun _ => rfl, ?_⟩
  have he : (fun k => rootFactor v ⟪k,w⟫_ℝ * f k) = g.f := by
    funext k
    by_cases h : g.f k = 0
    · simp [f, h]
    · have hn := (root_inverse hv (hw k (subset_closure (s := Function.support g.f) h))).1
      unfold f
      rw [mul_left_comm, mul_inv_cancel₀ hn, mul_one]
  cases g
  simp only [CompactTransfer.root, he]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem offsetRead_root (g : CompactTransfer) (v : ℂ) (w : Momentum)
    {A : Momentum → H} (ha : Continuous A) {M : ℝ} (hb : ∀ x, ‖A x‖ ≤ M) :
    v • (offsetRead A ((1/2:ℝ) • w) g + offsetRead A (-((1/2:ℝ) • w)) g) =
      offsetRead A 0 (g.root v w) := by
  rw [offsetRead_shift, offsetRead_shift A (-((1/2:ℝ) • w))]
  let r := g.shift ((1/2:ℝ) • w)
  let l := g.shift (-((1/2:ℝ) • w))
  unfold offsetRead
  rw [← integral_add (offsetRead_integrable r A 0 ha hb) (offsetRead_integrable l A 0 ha hb),
      ← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [g.root_test]
  unfold inverseKernel
  rw [map_smul, map_add]
  change v • (inverseKernel r.test x • _ + inverseKernel l.test x • _) =
      (v • (inverseKernel r.test x + inverseKernel l.test x)) • _
  rw [smul_assoc, add_smul]

end XuGap
