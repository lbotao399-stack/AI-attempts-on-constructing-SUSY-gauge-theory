import XuGap.WallStress
import XuGap.HookAxial
import XuGap.HookByParts
import XuGap.HookObservable

/-!
# The local action of the projected tensor, Xu E.1

The values can be i times the commutator on the common domain with
one fixed compact local word, or any one of its matrix elements.
The field input uses hook tests of arbitrary shape and support.
The only translation normalization is on the ordinary T charge.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

open MeasureTheory

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {K : Set Momentum}

/-- The sign is included in tensorWeight. This is the pairing of
−C with the projection of ∂T + c ∂F, after distributional differentiation.
In the two terms on the right the two remaining indices are raised. -/
def WeakHook (D : TripleIndex → HookFn →ₗ[ℝ] M)
    (B : RaisedStress M K) (J : DualCurrent M K) (c : ℝ) : Prop :=
  ∀ f : HookIdx → HookIdx → HookIdx → HookFn, IsHook f →
    (∀ i j k, HasCompactSupport (f i j k).val) →
    (∑ i, ∑ j, ∑ k, tensorWeight i j k • D (i,j,k) (f i j k)) =
    (∑ j, ∑ k, B.T j k (∑ i, hookSign i • hookD i (f i j k))) +
    c • (∑ i, ∑ j, J.F i j (∑ k, hookSign k • hookD k (f i j k)))

/-- Normalization of the stress tensor on a time profile of mass
one and any spatial cutoff of the indicated plateau and support.
The translation index here is raised. -/
def StressLaw (B : RaisedStress M K) (P : HookIdx → M) (R : ℝ) : Prop :=
  ∀ (g : ℝ → ℝ) (φ : Spatial → ℝ), ContDiff ℝ ∞ g → ContDiff ℝ ∞ φ →
    (∀ t, R < |t| → g t = 0) → (∫ t, g t) = 1 →
    (∀ y, ‖y‖ ≤ 2*R → φ y = 1) → (∀ y, 3*R ≤ ‖y‖ → φ y = 0) →
    ∀ f : HookFn, (∀ x, f.val x = φ (spatialPart x) * g (timePart x)) →
      ∀ j, B.T j 0 f = P j

variable {R : ℝ} {D : TripleIndex → HookFn →ₗ[ℝ] M}
  {B : RaisedStress M K} {J : DualCurrent M K} {c : ℝ} {P : HookIdx → M}

theorem StressLaw.profile (hp : StressLaw B P R) (hr : 0 < R) (j : HookIdx) :
    B.T j 0 (hookChi R * hookD 0 (hookTheta R)) = P j := by
  apply hp (deriv (hookStep R)) (fun y => hookWall (R⁻¹ • y)) _ _ _ (hookStep_mass hr) _ _ _ _ j
  · exact ((hookStep_smooth R).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · exact (hookWall.contDiff (n := ⊤)).comp (contDiff_const.smul contDiff_id)
  · intro t ht
    rw [(hookStep_const hr ht).deriv_eq,deriv_const']
  · intro y hy
    apply hookWall.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hr]
    change _ ≤ R * 2
    rwa [mul_comm R]
  · intro y hy
    apply hookWall.zero_of_le_dist
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hr]
    change R * 3 ≤ _
    rwa [mul_comm R]
  · intro x
    change (hookChi R).val x * (hookD 0 (hookTheta R)).val x = _
    rw [hookChi_apply,hookD_theta,if_pos rfl]

theorem WeakHook.to_ordinary (hd : WeakHook D B J c) (hr : 0 < R)
    (hs : apart (hookShell R) K) (a : HookIdx → ℝ) :
    (∑ i, ∑ j, ∑ k, tensorWeight i j k • D (i,j,k) (hookTest R a i j k)) =
      ∑ j, a j • B.T j 0 (hookChi R * hookD 0 (hookTheta R)) := by
  rw [hd _ (hookTest_shape R a) (hookTest_compact hr a)]
  have t (j k : HookIdx) := (B.locality j k).stress hr hs a j k
  have u (i j : HookIdx) := (J.remote i j).axial hr hs a i j
  simp only [hookTest,t,u,J.boundary_zero hr hs a,smul_zero,add_zero,B.ordinary hr hs a]

def hookCharge (D : TripleIndex → HookFn →ₗ[ℝ] M) (a : HookIdx → ℝ) (R : ℝ) : M :=
  ∑ p : TripleIndex, D p (hookScale R (hookComponent a p))

theorem WeakHook.ward (hd : WeakHook D B J c) (hr : 0 < R)
    (hs : apart (hookShell R) K) (hp : StressLaw B P R) (a : HookIdx → ℝ) :
    hookCharge D a R = ∑ j, a j • P j := by
  have h := hd.to_ordinary hr hs a
  simp only [hp.profile hr] at h
  unfold hookCharge
  simp only [Fintype.sum_prod_type,hookComponent,map_smul,← hookTest_scale hr]
  exact h

theorem WeakHook.eventual (hd : WeakHook D B J c) (hc : IsCompact K)
    (hp : ∀ᶠ R in atTop, StressLaw B P R) :
    ∀ᶠ R in atTop, ∀ a, hookCharge D a R = ∑ j, a j • P j := by
  filter_upwards [eventually_gt_atTop 0,hookShell_eventual hc,hp] with R hr hs h
  exact hd.ward hr hs h

#print axioms XuGap.StressLaw.profile
#print axioms XuGap.WeakHook.to_ordinary
#print axioms XuGap.WeakHook.ward
#print axioms XuGap.WeakHook.eventual

end XuGap
