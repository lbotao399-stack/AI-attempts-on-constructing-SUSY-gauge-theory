import XuGap.IteratedEnergy
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Polynomial bounds from an invariant formal-adjoint domain

Take the closure of x ↦ (N^m x) in a countable Hilbert product. Only
the zeroth coordinate of this closed space must still lie in the core.
Baire then controls the action of **each** field near zero.
-/
noncomputable section
open scoped InnerProductSpace Uniformity
open Filter Topology Set
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} (N : Module.End ℂ D)

def powerColumn : D →ₗ[ℂ] (ℕ → H) where
  toFun x m := ((N^m) x : H)
  map_add' x y := by ext m; simp
  map_smul' a x := by ext m; simp

def towerSpace : Submodule ℂ (ℕ → H) :=
  (LinearMap.range (powerColumn N)).topologicalClosure

def towerPoint (x : D) : towerSpace N :=
  ⟨powerColumn N x,(LinearMap.range (powerColumn N)).le_topologicalClosure ⟨x,rfl⟩⟩

def TowerDomain : Prop := ∀ v : towerSpace N, v.val 0 ∈ D

def fieldBall (F : CoreField D) (n : ℕ) : Set (towerSpace N) :=
  {v | ∀ z : D, ‖⟪v.val 0,(F.back z : H)⟫_ℂ‖ ≤ (n:ℝ) * ‖z‖}

theorem fieldBall_closed (F : CoreField D) (n : ℕ) : IsClosed (fieldBall N F n) := by
  simp only [fieldBall,setOf_forall]
  refine isClosed_iInter fun z => ?_
  exact isClosed_le (((continuous_apply 0).comp continuous_subtype_val).inner
    continuous_const).norm continuous_const

variable {N}

theorem TowerDomain.cover (hd : TowerDomain N) (F : CoreField D) :
    (⋃ n : ℕ, fieldBall N F n) = univ := by
  refine eq_univ_of_forall fun v => ?_
  let x : D := ⟨v.val 0,hd v⟩
  obtain ⟨n,hn⟩ := exists_nat_ge ‖F.act x‖
  refine mem_iUnion.mpr ⟨n,fun z => ?_⟩
  change ‖⟪(x : H),(F.back z : H)⟫_ℂ‖ ≤ _
  rw [← F.formal]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

theorem fieldBall_bound (F : CoreField D) {n : ℕ} {v : towerSpace N} {x : D}
    (he : v.val 0 = x) (hv : v ∈ fieldBall N F n) : ‖F.act x‖ ≤ (n:ℝ) := by
  have h := hv (F.act x)
  rw [he,← F.formal] at h
  have h := (Complex.re_le_norm _).trans h
  change RCLike.re (⟪(F.act x : H),(F.act x : H)⟫_ℂ) ≤ _ at h
  rw [inner_self_eq_norm_sq,Submodule.norm_coe,sq] at h
  by_cases hz : F.act x = 0
  · simp [hz]
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hz)

theorem PowerColumn.tendsto {x : ℕ → D}
    (h : ∀ k, Tendsto (fun n => ep N k (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => towerPoint N (x n)) atTop (𝓝 0) := by
  rw [tendsto_subtype_rng]
  apply tendsto_pi_nhds.mpr
  intro k
  change Tendsto (fun n => ((N^k) (x n) : H)) atTop (𝓝 0)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (h k)

variable [CompleteSpace H]

theorem TowerDomain.sequential (hd : TowerDomain N) (F : CoreField D) {x : ℕ → D}
    (h : ∀ k, Tendsto (fun n => ep N k (x n)) atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ᶠ n in atTop, ‖F.act (x n)‖ ≤ c := by
  haveI : CompleteSpace (towerSpace N) :=
    (LinearMap.range (powerColumn N)).isClosed_topologicalClosure.completeSpace_coe
  haveI : (𝓤 (↥(towerSpace N))).IsCountablyGenerated := by
    rw [uniformity_subtype]
    infer_instance
  obtain ⟨n,v,hv⟩ := nonempty_interior_of_iUnion_of_closed (fieldBall_closed N F) (hd.cover F)
  let y : D := ⟨v.val 0,hd v⟩
  have ht : Tendsto (fun j => v + towerPoint N (x j)) atTop (𝓝 v) := by
    simpa using (PowerColumn.tendsto h).const_add v
  refine ⟨(n:ℝ) + ‖F.act y‖,?_⟩
  filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hv)] with j hj
  have he : (v + towerPoint N (x j)).val 0 = ((y + x j : D) : H) := by
    change v.val 0 + ((N^0) (x j) : H) = _
    simp [y]
  have hb := fieldBall_bound F he hj
  rw [map_add] at hb
  exact (le_of_eq (congrArg norm (add_sub_cancel_left (F.act y) (F.act (x j))).symm)).trans
    ((norm_sub_le _ _).trans (add_le_add hb le_rfl))

#print axioms XuGap.fieldBall_closed
#print axioms XuGap.TowerDomain.cover
#print axioms XuGap.fieldBall_bound
#print axioms XuGap.PowerColumn.tendsto
#print axioms XuGap.TowerDomain.sequential

end XuGap
