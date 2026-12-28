import XuGap.HookStep
import XuGap.HookScaling

/-!
# Compact tests and support of the spatial boundary terms

The annulus in this file is common to the stress, axial curl and
current terms. It can be separated from any one fixed compact set.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

def hookWall : ContDiffBump (0 : Spatial) := ⟨2,3,by norm_num,by norm_num⟩

def hookChi (R : ℝ) : HookFn := hookScale R
  ⟨fun x => hookWall (spatialPart x), (hookWall.contDiff (n := ⊤)).comp spatialPart.contDiff⟩

def hookInside (R : ℝ) : Set Momentum :=
  {x | |timePart x| ≤ R ∧ ‖spatialPart x‖ ≤ 3 * R}

def hookShell (R : ℝ) : Set Momentum :=
  {x | x ∈ hookInside R ∧ 2 * R ≤ ‖spatialPart x‖}

def InStrip (R : ℝ) (f : HookFn) : Prop := ∀ x, R < |timePart x| → f.val x = 0

theorem hookInside_compact (R : ℝ) : IsCompact (hookInside R) := by
  have h : IsClosed (hookInside R) :=
    (isClosed_le timePart.continuous.abs continuous_const).inter
      (isClosed_le spatialPart.continuous.norm continuous_const)
  apply (isCompact_closedBall (0 : Momentum) (R + 3*R)).of_isClosed_subset h
  rintro x ⟨ht,hx⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (split_norm x).trans (add_le_add ht hx)

theorem hookShell_compact (R : ℝ) : IsCompact (hookShell R) :=
  (hookInside_compact R).inter_right (isClosed_le continuous_const spatialPart.continuous.norm)

variable {R : ℝ} {f : HookFn}

theorem InStrip.diff (hf : InStrip R f) (i : HookIdx) : InStrip R (hookD i f) := by
  intro x hx
  have he : f.val =ᶠ[𝓝 x] (0 : HookFn).val := by
    filter_upwards [(isOpen_lt continuous_const timePart.continuous.abs).mem_nhds hx] with y hy
    exact hf y hy
  have hd := (hookD_local i he).eq_of_nhds
  rw [map_zero] at hd
  exact hd

theorem hookChi_apply (R : ℝ) (x : Momentum) :
    (hookChi R).val x = hookWall (R⁻¹ • spatialPart x) := by
  change hookWall (spatialPart (R⁻¹ • x)) = _
  rw [map_smul]

theorem hookChi_one (hr : 0 < R) (x : Momentum) (hx : ‖spatialPart x‖ ≤ 2*R) :
    (hookChi R).val x = 1 := by
  rw [hookChi_apply]
  apply hookWall.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hr]
  change _ ≤ R * 2
  rwa [mul_comm R]

theorem hookChi_zero (hr : 0 < R) (x : Momentum) (hx : 3*R ≤ ‖spatialPart x‖) :
    (hookChi R).val x = 0 := by
  rw [hookChi_apply]
  apply hookWall.zero_of_le_dist
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hr]
  change R * 3 ≤ _
  rwa [mul_comm R]

theorem hookChi_support (hr : 0 < R) (hf : InStrip R f) :
    Function.support (hookChi R * f).val ⊆ hookInside R := by
  intro x hx
  change (hookChi R).val x * f.val x ≠ 0 at hx
  exact ⟨le_of_not_gt (fun h => hx (by rw [hf x h,mul_zero])),
    le_of_not_gt (fun h => hx (by rw [hookChi_zero hr x h.le,zero_mul]))⟩

theorem hookChi_compact (hr : 0 < R) (hf : InStrip R f) :
    HasCompactSupport (hookChi R * f).val :=
  HasCompactSupport.of_support_subset_isCompact (hookInside_compact R) (hookChi_support hr hf)

theorem hookChi_boundary (hr : 0 < R) (hf : InStrip R f) (i : HookIdx) :
    tsupport (hookD i (hookChi R) * f).val ⊆ hookShell R := by
  apply closure_minimal _ (hookShell_compact R).isClosed
  intro x hx
  change (hookD i (hookChi R)).val x * f.val x ≠ 0 at hx
  have h (c : HookFn) (hc : hookD i c = 0)
      (he : (hookChi R).val =ᶠ[𝓝 x] c.val) : False := by
    have d := (hookD_local i he).eq_of_nhds
    rw [hc] at d
    exact hx (by rw [d]; exact zero_mul _)
  refine ⟨⟨le_of_not_gt (fun ht => hx (by rw [hf x ht,mul_zero])),?_⟩,?_⟩
  · by_contra! hv
    apply h 0 (map_zero _)
    filter_upwards [(isOpen_lt continuous_const spatialPart.continuous.norm).mem_nhds hv] with y hy
    exact hookChi_zero hr y (le_of_lt hy)
  · by_contra! hv
    apply h 1 (hookD_one i)
    filter_upwards [(isOpen_lt spatialPart.continuous.norm continuous_const).mem_nhds hv] with y hy
    exact hookChi_one hr y (le_of_lt hy)

#print axioms XuGap.hookInside_compact
#print axioms XuGap.hookShell_compact
#print axioms XuGap.InStrip.diff
#print axioms XuGap.hookChi_apply
#print axioms XuGap.hookChi_one
#print axioms XuGap.hookChi_zero
#print axioms XuGap.hookChi_support
#print axioms XuGap.hookChi_compact
#print axioms XuGap.hookChi_boundary

end XuGap
