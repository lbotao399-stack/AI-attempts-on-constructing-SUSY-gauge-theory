import SelectedSector.GroundSlabs

/-! Let only the middle interval grow, keeping the same four
smooth tests. The continuum projection formula is for their
ordered limit at fixed width. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2100000

open NativeSchwartz
section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {ι : Type} (M : ι → OriginalU06HeatFamily851 S)
    (h k : ℕ)

theorem slabSmear.continuous (a : Node ι) : Continuous (slabSmear M h a k) := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  let B := ‖(M a.i).matrix (originalWordHeatTime851 h / 2)‖
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_id : Tendsto (fun x : H => x) (𝓝 v) (𝓝 v))).const_mul B
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun u => ?_) ht
  rw [slabSmear,slabSmear,←integral_sub (slab_integrable _ _ _ _ _) (slab_integrable _ _ _ _ _)]
  simp only [←smul_sub,←map_sub]
  exact shortBump_bound _ _ fun x _ =>
    (a.shifted M h x).le_of_opNorm_le (a.shifted_bound M h x) _

theorem slab_wait (i : ι) (n : ℕ) (v : H) :
    slabSmear M h ⟨i,0,0,n⟩ k v = slabSmear M h ⟨i,0,0,0⟩ k (euclideanStep S n v) := by
  simp only [slabSmear,Node.shifted,ContinuousLinearMap.mul_apply,step_zero,
    ContinuousLinearMap.one_apply]
end

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

variable {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable (R : Primary D W L J)

variable [Countable J] {i : Bool × W} {ξ : ℂ}
variable {a : OriginalRealCompactTest} (hc : Chiral R.fields i) (ha : (∫ x, a.val x) = 1)

include hc ha in
theorem Primary.fixed_limit (h k : ℕ) :
    Tendsto (fun n => ⟪(R.Ω:H),slabWord R.M h k R.Ω (reflectedPair i (R.reverseLabel i) n)⟫_ℂ)
      atTop (𝓝 ((‖S.cut 0 (ordered R.fields i a a)‖^2 : ℝ) : ℂ)) := by
  let w := slabWord R.M h k R.Ω (originPair i)
  let b : Node (Bool × W) := ⟨R.reverseLabel i,0,0,0⟩
  have he : ⟪(R.Ω:H),slabWord R.M h k (S.cut 0 w) (originPair (R.reverseLabel i))⟫_ℂ =
      ((‖S.cut 0 (ordered R.fields i a a)‖^2 : ℝ) : ℂ) := by
    rw [R.slab_reverse hc ha h k ((S.cut_band 0).idem _)]
    unfold w
    rw [R.slab_ground hc ha]
    have hid := (S.cut_band 0).hermitian (ordered R.fields i a a)
      (S.cut 0 (ordered R.fields i a a))
    rw [(S.cut_band 0).idem] at hid
    rw [←hid]
    simpa using (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (S.cut 0 (ordered R.fields i a a)))
  rw [←he]
  have e := slabSmear.continuous R.M h k b
  refine (tendsto_const_nhds.inner (𝕜:=ℂ)
    (((e.comp e).tendsto _).comp (step_ground S w))).congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply,w,originPair,reflectedPair,slabWord,b]
  rw [slab_wait R.M h k _ n]

#print axioms XuGap.SelectedSector.slabSmear.continuous
#print axioms XuGap.SelectedSector.slab_wait
#print axioms XuGap.SelectedSector.Primary.fixed_limit
end XuGap.SelectedSector
