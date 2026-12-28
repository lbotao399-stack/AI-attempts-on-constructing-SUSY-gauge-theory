import XuGap.ExponentCover

/-!
# Common positive remainder exponent on a bounded family of exterior tests

Use the Baire property on one fixed-support test space. The coefficient,
exponent and start of the tail may all depend on an individual test
before applying this result.
-/
noncomputable section
open Filter Topology Set TopologicalSpace
open scoped Pointwise
namespace XuGap

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] (L : ℝ → E →L[ℂ] ℂ)

variable [BaireSpace E]

omit [ContinuousSMul ℂ E] in
theorem powerSet_local (h : TestPowers L) :
    ∃ (U : Set E) (n : ℕ), U ∈ 𝓝 0 ∧ ∀ t : ℝ, n ≤ t → ∀ y ∈ U,
      ‖L t y‖ ≤ (2*n:ℝ) * Real.exp (-((n:ℝ)+1)⁻¹*t) := by
  obtain ⟨n,x,hx⟩ := nonempty_interior_of_iUnion_of_closed
    (powerSet_closed L) (powerSet_cover L h)
  have a : x ∈ powerSet L n := interior_subset hx
  have b : Tendsto (fun y : E => x + y) (𝓝 0) (𝓝 x) := by
    simpa using ((continuous_const (y := x)).add continuous_id).tendsto (0:E)
  refine ⟨(fun y => x + y) ⁻¹' powerSet L n,n,
    b (mem_interior_iff_mem_nhds.mp hx),?_⟩
  intro t ht y hy
  have u : x + y ∈ powerSet L n := hy
  have v := norm_sub_le (L t (x+y)) (L t x)
  rw [map_add,add_sub_cancel_left,← map_add] at v
  refine v.trans ((add_le_add (u t ht) (a t ht)).trans_eq ?_)
  ring

omit [ContinuousSMul ℂ E] in
theorem TestPowers.uniform (h : TestPowers L) {K : Set E}
    (hk : Bornology.IsVonNBounded ℂ K) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop, ∀ y ∈ K, ‖L t y‖ ≤ C * Real.exp (-δ*t) := by
  obtain ⟨U,n,hu,hb⟩ := powerSet_local L h
  obtain ⟨r,hr,e⟩ := (hk hu).exists_pos
  refine ⟨r*(2*n),((n:ℝ)+1)⁻¹,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (n:ℝ)] with t ht
  intro y hy
  have er : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_of_nonneg hr.le]
  obtain ⟨x,hx,rfl⟩ := Set.mem_smul_set.mp (e (r:ℂ) er.ge hy)
  rw [map_smul,norm_smul,er,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb t ht x hx) hr.le

theorem TestPowers.compact (h : TestPowers L) {K : Set E} (hk : IsCompact K) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop, ∀ y ∈ K, ‖L t y‖ ≤ C * Real.exp (-δ*t) :=
  TestPowers.uniform L h (hk.totallyBounded.isVonNBounded ℂ)

#print axioms XuGap.powerSet_local
#print axioms XuGap.TestPowers.uniform
#print axioms XuGap.TestPowers.compact

end XuGap
