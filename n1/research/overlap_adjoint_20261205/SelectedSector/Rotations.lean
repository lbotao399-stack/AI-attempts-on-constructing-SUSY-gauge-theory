import SelectedSector.ScalarShell
import XuGap.NativeWardScalar947

/-! One finite roster from the common A field space. At one fixed
spatial direction, a right rotation of a scalar pair agrees with a
left rotation by the stabilizer law. Only the averaged error matters. -/
noncomputable section
open Set Filter Topology
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [AddCommGroup Y] [Module ℂ Y]

variable {G : Type} [Fintype G]

structure Rotations (b : Y →ₗ[ℂ] E) (q : E →ₗ[ℂ] F) (neutral : Submodule ℂ E)
    (G : Type) [Fintype G] where
  shell : ScalarShell b q neutral
  act : G → E →ₗ[ℂ] E
  weight : G → ℂ
  total : ∑ g, weight g = 1
  averaged : ∀ x, (∑ g, weight g • act g x) ∈ neutral
  left : G → E →ₗ[ℂ] E
  spinZero : E →ₗ[ℂ] E
  unchanged : ∀ g x, spinZero (left g x) = spinZero x
  closed : ∀ g x, q x = 0 → q (left g x) = 0
  positive : ∀ x, q x = 0 → spinZero x = 0 → ∃ y, b y = x

variable {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] F} {neutral : Submodule ℂ E}
    (A : Rotations b q neutral G)

def Rotations.defect : E →ₗ[ℂ] E :=
  ∑ g, A.weight g • (A.act g - A.left g)

omit [FiniteDimensional ℂ E] in
theorem Rotations.defect_apply (x : E) :
    A.defect x = ∑ g, A.weight g • (A.act g x - A.left g x) := by
  simp only [defect,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.sub_apply]

omit [FiniteDimensional ℂ E] in
theorem Rotations.left_exact (x : E) (hx : q x = 0) :
    ∃ y, b y = x - ∑ g, A.weight g • A.left g x := by
  apply A.positive
  · simp only [map_sub,map_sum,map_smul,hx,fun g => A.closed g x hx,smul_zero,
      Finset.sum_const_zero,sub_zero]
  · simp only [map_sub,map_sum,map_smul,A.unchanged,←Finset.sum_smul,A.total,one_smul,sub_self]

/-- Only the fixed rotation defect has to vanish. The coefficient
need not be invariant under all rotations or have a limiting value. -/
theorem Rotations.fixed_exact (x : E) (hx : q x = 0) (hd : A.defect x = 0) :
    ∃ y, b y = x := by
  rw [A.defect_apply] at hd
  simp_rw [smul_sub] at hd
  rw [Finset.sum_sub_distrib,sub_eq_zero] at hd
  obtain ⟨y,hy⟩ := A.left_exact x hx
  rw [← hd] at hy
  have h0 := LinearMap.congr_fun A.shell.square y
  change q (b y) = 0 at h0
  rw [hy,map_sub,hx,zero_sub,neg_eq_zero] at h0
  obtain ⟨z,hz⟩ := A.shell.scalar_exact _ (A.averaged x) h0
  exact ⟨y+z,by rw [map_add,hy,hz,sub_add_cancel]⟩

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem Rotations.bound (m : E →ₗ[ℂ] W) (hw : ∀ y, m (b y) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖m x‖ ≤ K * max ‖q x‖ ‖A.defect x‖ := by
  obtain ⟨K,hK,h⟩ := invariant_bound (q.prod A.defect) b ⊤ m
    (fun x _ hx => A.fixed_exact x (congrArg Prod.fst hx) (congrArg Prod.snd hx)) hw
  exact ⟨K,hK,fun x => h x trivial⟩

theorem Rotations.vanish (m : E →ₗ[ℂ] W) (hw : ∀ y, m (b y) = 0)
    (D : ℕ → E) (h : Tendsto (fun n => q (D n)) atTop (𝓝 0))
    (ha : Tendsto (fun n => A.defect (D n)) atTop (𝓝 0)) :
    Tendsto (fun n => m (D n)) atTop (𝓝 0) :=
  invariant_limit (q.prod A.defect) b ⊤ m
    (fun x _ hx => A.fixed_exact x (congrArg Prod.fst hx) (congrArg Prod.snd hx))
    hw D (fun _ => trivial) (h.prodMk_nhds ha)

omit [FiniteDimensional ℂ E] in
theorem Rotations.finite_error (D : ℕ → E)
    (hr : ∀ g, Tendsto (fun n => A.act g (D n) - A.left g (D n)) atTop (𝓝 0)) :
    Tendsto (fun n => A.defect (D n)) atTop (𝓝 0) := by
  simp_rw [A.defect_apply]
  simpa only [smul_zero,Finset.sum_const_zero] using
    tendsto_finset_sum Finset.univ (fun g _ => (hr g).const_smul (A.weight g))

#print axioms XuGap.SelectedSector.Rotations
#print axioms XuGap.SelectedSector.Rotations.defect
#print axioms XuGap.SelectedSector.Rotations.defect_apply
#print axioms XuGap.SelectedSector.Rotations.left_exact
#print axioms XuGap.SelectedSector.Rotations.fixed_exact
#print axioms XuGap.SelectedSector.Rotations.bound
#print axioms XuGap.SelectedSector.Rotations.vanish
#print axioms XuGap.SelectedSector.Rotations.finite_error
end XuGap.SelectedSector
