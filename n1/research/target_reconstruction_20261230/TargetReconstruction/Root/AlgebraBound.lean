import TargetReconstruction.Root.Nodes
import TargetReconstruction.ScalingClause.Family

namespace TargetReconstruction.Algebra
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}

open Scaling

/-- Summable complex coefficients on the natural numbers. -/
abbrev Seq := ↥(lp (fun _ : ℕ => ℂ) 1)

/-- The norm in this space is the sum of the absolute values. -/
theorem seq_sum (a : Seq) : HasSum (fun n => ‖a n‖) ‖a‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) a

/-- A bounded sequence defines a functional on the coefficient space. -/
theorem pairing (b : ℕ → ℂ) {C : ℝ} (hb : ∀ n, ‖b n‖ ≤ C) :
    ∃ L : Seq →L[ℂ] ℂ, ∀ a, L a = ∑' n, a n * b n := by
  have h (a : Seq) (n : ℕ) : ‖a n * b n‖ ≤ ‖a n‖ * C := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _)
  have hs (a : Seq) : Summable fun n => a n * b n :=
    .of_norm_bounded ((seq_sum a).summable.mul_right C) (h a)
  let L : Seq →ₗ[ℂ] ℂ :=
    { toFun := fun a => ∑' n, a n * b n
      map_add' := fun a c => by
        simp only [lp.coeFn_add, Pi.add_apply, add_mul, (hs a).tsum_add (hs c)]
      map_smul' := fun c a => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left, RingHom.id_apply] }
  refine ⟨L.mkContinuous C (fun a => ?_),fun _ => rfl⟩
  rw [mul_comm]
  exact (norm_tsum_le_tsum_norm (hs a).norm).trans
    (((hs a).norm.tsum_le_tsum (h a) ((seq_sum a).summable.mul_right C)).trans_eq
      ((seq_sum a).mul_right C).tsum_eq)

/-- Continuous functionals commute with absolutely summable combinations from a compact path. -/
theorem combine (g : ℝ → Test) (hg : Continuous g) (t : ℕ → ℝ)
    (ht : ∀ n, t n ∈ Set.Icc (-1) 1) (a : Seq) :
    ∃ f : Test, ∀ l : Test →L[ℂ] ℂ, (∑' n, a n * l (g (t n))) = l f := by
  have hb (u : Test → ℝ) (hu : Continuous u) : ∃ C, ∀ n, u (g (t n)) ≤ C := by
    obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (-1:ℝ) 1)).bddAbove_image (hu.comp hg).continuousOn
    exact ⟨C,fun n => hC ⟨_,ht n,rfl⟩⟩
  obtain ⟨f,_,hf⟩ := exists_integral (μ := Measure.count) (fun n => a n • g (t n))
    (continuous_of_discreteTopology) (fun k m => by
      obtain ⟨C,hC⟩ := hb _ ((schwartz_withSeminorms ℂ Space ℂ).continuous_seminorm (k,m))
      apply integrable_count_iff.mpr
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        ((seq_sum a).summable.mul_right C)
      rw [Real.norm_of_nonneg (apply_nonneg _ _),map_smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))
  refine ⟨f,fun l => ?_⟩
  obtain ⟨C,hC⟩ := hb _ l.continuous.norm
  have hi : Integrable (fun n => l (a n • g (t n))) Measure.count := by
    apply integrable_count_iff.mpr
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((seq_sum a).summable.mul_right C)
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)
  rw [← hf,integral_countable hi]
  simp [measureReal_def]

/-- Pointwise bounded functionals are uniformly bounded on each compact test path. -/
theorem path_bound {ι : Type} (l : ι → Test →L[ℂ] ℂ)
    (h : ∀ f, ∃ C, ∀ i, ‖l i f‖ ≤ C) (g : ℝ → Test) (hg : Continuous g) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ i, ‖l i (g t)‖ ≤ C := by
  by_contra! bad
  choose t ht i hi using fun n : ℕ => bad n
  have hb (j : ι) : ∃ C, ∀ n, ‖l j (g (t n))‖ ≤ C := by
    obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (-1:ℝ) 1)).bddAbove_image
      ((l j).continuous.norm.comp hg).continuousOn
    exact ⟨C,fun n => hC ⟨_,ht n,rfl⟩⟩
  choose L hL using fun j => pairing (fun n => l j (g (t n))) (hb j).choose_spec
  obtain ⟨C,hC⟩ := banach_steinhaus (g := L) (fun a => by
    obtain ⟨f,hf⟩ := combine g hg t ht a
    obtain ⟨c,hc⟩ := h f
    exact ⟨c,fun j => by rw [hL,hf]; exact hc j⟩)
  obtain ⟨n,hn⟩ := exists_nat_gt C
  have hle := (L (i n)).le_of_opNorm_le (hC _) (lp.single 1 n 1)
  rw [hL,lp.norm_single zero_lt_one] at hle
  simp [lp.single_apply,Pi.single_apply,ite_mul] at hle
  exact (hi n).not_ge (hle.trans hn.le)

end
end TargetReconstruction.Algebra
