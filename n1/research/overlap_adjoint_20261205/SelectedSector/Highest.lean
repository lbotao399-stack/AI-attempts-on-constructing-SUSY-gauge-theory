import SelectedSector.MovingShell

/-! Positive-spin shell data on the actual highest closed space Z.
The exact subspace is the intersection with the physical image of b.
The moving incoming map includes the source highest projection and
normalization, which need not converge separately. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {E : Type} [AddCommGroup E] [Module ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {Z : Submodule ℂ E}
variable {Y V U : Type} [AddCommGroup Y] [Module ℂ Y] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [AddCommGroup U] [Module ℂ U]
    {b : Y →ₗ[ℂ] E}

structure Highest (b : Y →ₗ[ℂ] E) (Z : Submodule ℂ E) (H V U : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [AddCommGroup U] [Module ℂ U] where
  T : ℕ → E →ₗ[ℂ] H
  inj : ∀ n, Function.Injective (T n)
  q : ℕ → H →L[ℂ] V
  freeQ : H →L[ℂ] V
  charge : Tendsto q atTop (𝓝 freeQ)
  kill : ∀ n x, x ∈ Z → q n (T n x) = 0
  top : ℕ → H →L[ℂ] H
  freeTop : H →L[ℂ] H
  project : Tendsto top atTop (𝓝 freeTop)
  select : ∀ n x, x ∈ Z → top n (T n x) = T n x
  scale : ℕ → ℂ
  source : ℕ → U →ₗ[ℂ] Y
  incoming : ∀ n y, b (source n y) ∈ Z
  freeB : U →ₗ[ℂ] H
  limit : ∀ y, Tendsto (fun n => scale n • T n (b (source n y))) atTop (𝓝 (freeB y))
  shell : ℕ → H →L[ℂ] H
  freeShell : H →L[ℂ] H
  acts : Tendsto shell atTop (𝓝 freeShell)
  error : ℕ → ℝ
  small : Tendsto error atTop (𝓝 0)
  near : ∀ᶠ n in atTop, ∀ x ∈ Z, ‖T n x‖ = 1 →
    ∃ y, b y ∈ Z ∧ ‖T n (b y) - shell n (T n x)‖ ≤ error n

variable (D : Highest b Z H V U)

def Highest.closed : Submodule ℂ H :=
  LinearMap.ker D.freeQ.toLinearMap ⊓ LinearMap.ker (D.freeTop - 1).toLinearMap

omit [FiniteDimensional ℂ H] in
theorem Highest.closed_limit {u : ℕ → H} (hu : ∀ n, u n ∈ Z.map (D.T n))
    (h : ∀ n, ‖u n‖ = 1) {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : H}
    (hx : Tendsto (u ∘ φ) atTop (𝓝 x)) : x ∈ D.closed := by
  refine ⟨moving_kernel D.charge h ?_ hφ hx,
    moving_kernel (D.project.sub_const 1) h ?_ hφ hx⟩
  · intro n
    obtain ⟨z,hz,e⟩ := hu n
    rw [←e,D.kill n z hz]
  intro n
  obtain ⟨z,hz,e⟩ := hu n
  rw [←e,ContinuousLinearMap.sub_apply,D.select n z hz,ContinuousLinearMap.one_apply,sub_self]

def Highest.transport : Transport Z (Z ⊓ LinearMap.range b) H where
  T := D.T
  inj := D.inj
  sub := inf_le_left
  closed := D.closed
  exacts := LinearMap.range D.freeB
  free _ hu h _ hφ _ hx := D.closed_limit hu h hφ hx
  lift := by
    rintro _ ⟨y,rfl⟩
    refine ⟨_,fun n => ?_,D.limit y⟩
    exact Submodule.smul_mem _ (D.scale n)
      ⟨b (D.source n y),⟨D.incoming n y,⟨D.source n y,rfl⟩⟩,rfl⟩
  shell := D.freeShell.toLinearMap
  small u hu h := by
    apply moving_shell D.acts h D.small
    filter_upwards [D.near] with n hn
    obtain ⟨z,hz,e⟩ := hu n
    obtain ⟨y,hy,k⟩ := hn z hz (e ▸ h n)
    rw [←e]
    exact ⟨D.T n (b y),⟨b y,⟨hy,⟨y,rfl⟩⟩,rfl⟩,k⟩

#print axioms XuGap.SelectedSector.Highest
#print axioms XuGap.SelectedSector.Highest.closed
#print axioms XuGap.SelectedSector.Highest.closed_limit
#print axioms XuGap.SelectedSector.Highest.transport
end XuGap.SelectedSector
