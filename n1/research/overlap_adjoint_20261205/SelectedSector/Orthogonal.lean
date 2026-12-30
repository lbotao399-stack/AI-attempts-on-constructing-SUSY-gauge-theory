import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A nontrivial physical class gives moving, normalized representatives
orthogonal to the transported exact space. Only the moving Hilbert
norm is used. The physical transport need not be bounded uniformly. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {E : Type} [AddCommGroup E] [Module ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {Z B : Submodule ℂ E}

theorem unit_orthogonal (T : E →ₗ[ℂ] H) (hT : Function.Injective T)
    (h : B ≤ Z) (hne : ¬ Z ≤ B) :
    ∃ u ∈ Z.map T, ‖u‖ = 1 ∧ u ∈ (B.map T)ᗮ := by
  obtain ⟨x,hx,hb⟩ := Set.not_subset.mp (show ¬ (Z:Set E) ⊆ B from hne)
  let P := (B.map T).orthogonalProjection
  let y := T x - (P (T x):H)
  have hm : y ∈ Z.map T :=
    (Z.map T).sub_mem ⟨x,hx,rfl⟩ ((Submodule.map_mono (f:=T) h) (P (T x)).property)
  have ho : y ∈ (B.map T)ᗮ := Submodule.sub_orthogonalProjection_mem_orthogonal (T x)
  have hy : y ≠ 0 := by
    intro he
    obtain ⟨z,hz,e⟩ := (P (T x)).property
    exact hb ((hT (e.trans (sub_eq_zero.mp he).symm)) ▸ hz)
  refine ⟨(‖y‖:ℂ)⁻¹ • y,(Z.map T).smul_mem _ hm,?_,(B.map T)ᗮ.smul_mem _ ho⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

theorem moving_vector (T : ℕ → E →ₗ[ℂ] H) (hT : ∀ n, Function.Injective (T n))
    (h : B ≤ Z) (hne : ¬ Z ≤ B) :
    ∃ (u : ℕ → H) (a : H) (φ : ℕ → ℕ), ‖a‖ = 1 ∧ StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 a) ∧
      ∀ n, u n ∈ Z.map (T n) ∧ ‖u n‖ = 1 ∧ u n ∈ (B.map (T n))ᗮ := by
  choose u hu hu' using fun n => unit_orthogonal (T n) (hT n) h hne
  letI := FiniteDimensional.proper ℂ H
  obtain ⟨a,ha,φ,hφ,e⟩ := (isCompact_sphere (0:H) 1).tendsto_subseq
    (fun n => mem_sphere_zero_iff_norm.mpr (hu' n).1)
  exact ⟨u,a,φ,mem_sphere_zero_iff_norm.mp ha,hφ,e,fun n => ⟨hu n,hu' n⟩⟩

omit [FiniteDimensional ℂ H] in
theorem annihilate {T : ℕ → E →ₗ[ℂ] H} {u v : ℕ → H} {a b : H}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (e : Tendsto (u ∘ φ) atTop (𝓝 a))
    (ho : ∀ n, u n ∈ (B.map (T n))ᗮ) (hm : ∀ n, v n ∈ B.map (T n))
    (hv : Tendsto (v ∘ φ) atTop (𝓝 b)) : ⟪a,b⟫_ℂ = 0 := by
  apply tendsto_nhds_unique (e.inner hv)
  exact tendsto_const_nhds.congr' (hφ.tendsto_atTop.eventually (Eventually.of_forall
    fun n => ((Submodule.mem_orthogonal' _ _).mp (ho n) _ (hm n)).symm))

#print axioms XuGap.SelectedSector.unit_orthogonal
#print axioms XuGap.SelectedSector.moving_vector
#print axioms XuGap.SelectedSector.annihilate
end XuGap.SelectedSector
