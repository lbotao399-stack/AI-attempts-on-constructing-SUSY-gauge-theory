import LocalBounds.MeanKernel
import LocalBounds.Gram

/-!
# Cone averages and the unique translation-invariant vector

The vacuum and all finite translation differences have dense span.
This avoids any separability or absolutely continuous spectrum assumption.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : Fields m t Λ} {a : Λ}
local notation "OpH" => H →L[ℂ] H

def Compose.meanSeeds (m : Motion s) : Set H :=
  insert (s.Ω:H) (range fun a : Spacetime × H => m.U a.1 a.2 - a.2)

theorem Compose.mean_total (g : Generators m) :
    Dense (Submodule.span ℂ (meanSeeds m) : Set H) := by
  let A := Submodule.span ℂ (meanSeeds m)
  have h : A.topologicalClosure = ⊤ := by
    refine closed_total A.isClosed_topologicalClosure (fun u : meanSeeds m => u.val)
      (fun i => A.le_topologicalClosure (Submodule.subset_span i.property)) ?_
    intro v hv
    have h₀ : ⟪(s.Ω:H),v⟫_ℂ = 0 := hv ⟨_,Or.inl rfl⟩
    have hm (x : Spacetime) : m.U x v = v := by
      apply ext_inner_left ℂ
      intro u
      have he : ⟪m.U (-x) u - u,v⟫_ℂ = 0 := hv ⟨_,Or.inr ⟨(-x,u),rfl⟩⟩
      rw [inner_sub_left,← ContinuousLinearMap.adjoint_inner_right,m.unitary,neg_neg] at he
      exact sub_eq_zero.mp he
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (invariant_unique g v hm)
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K,show ‖(s.Ω:H)‖ = 1 from s.unit] at h₀
    simp at h₀
    rw [h₀,zero_smul]
  intro x
  change x ∈ A.topologicalClosure
  rw [h]
  trivial

theorem Compose.vacuum_mean (g : Generators m) {v : H} (hv : ⟪(s.Ω:H),v⟫_ℂ = 0) (w : H) :
    Tendsto (coneMean (fun x => ⟪w,m.U (-x) v⟫_ℂ)) atTop (𝓝 0) := by
  let f (u : H) (x : Spacetime) := ⟪u,m.U (-x) v⟫_ℂ
  have hc (u : H) : Continuous (f u) :=
    continuous_const.inner ((m.strong v).comp continuous_neg)
  have hb (u : H) (x : Spacetime) : ‖f u x‖ ≤ ‖u‖ * ‖v‖ := by
    unfold f
    exact (norm_inner_le_norm _ _).trans_eq (by rw [m.unit_norm])
  refine BoostCover.extend_zero (fun u n => coneMean (f u) n) ‖v‖ ?_ ?_ (mean_total g w)
  · intro u z n
    rw [← mean_sub (hc u) (hc z),dist_eq_norm,mul_comm]
    apply mean_bound
    intro x
    simpa only [f,inner_sub_left] using hb (u-z) x
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u h =>
    rcases h with rfl|⟨⟨y,b⟩,rfl⟩
    · have hz (x : Spacetime) : f (s.Ω:H) x = 0 := by
        unfold f
        rw [← ContinuousLinearMap.adjoint_inner_left,m.unitary,neg_neg,ground_fixed g,hv]
      simp only [coneMean,hz,smul_zero,integral_zero]
      exact tendsto_const_nhds
    · refine (mean_translate (hc b) (hb b) y).congr' (Eventually.of_forall fun n => ?_)
      rw [← mean_sub (f := fun x => f b (x+y)) (hf := (hc b).comp (continuous_id.add continuous_const)) (hg := hc b)]
      apply congrArg (fun r => coneMean r n)
      funext x
      change ⟪b,m.U (-(x+y)) v⟫_ℂ - ⟪b,m.U (-x) v⟫_ℂ =
        ⟪m.U y b-b,m.U (-x) v⟫_ℂ
      rw [inner_sub_left,← ContinuousLinearMap.adjoint_inner_right,m.unitary,
        ← ContinuousLinearMap.mul_apply,← m.add,neg_add_rev]
  | zero =>
    simp only [f,inner_zero_left,coneMean,smul_zero,integral_zero]
    exact tendsto_const_nhds
  | add u z _ _ hu hz =>
    refine (show Tendsto (fun n => coneMean (f u) n + coneMean (f z) n) atTop (𝓝 0)
      from by simpa using hu.add hz).congr' (Eventually.of_forall fun n => ?_)
    rw [← mean_add (hc u) (hc z)]
    simp only [f,inner_add_left]
  | smul c u _ hu =>
    refine (show Tendsto (fun n => conj c * coneMean (f u) n) atTop (𝓝 0)
      from by simpa using hu.const_mul (conj c)).congr' (Eventually.of_forall fun n => ?_)
    rw [← mean_const]
    simp only [f,inner_smul_left]

#print axioms XuGap.Compose.mean_total
#print axioms XuGap.Compose.vacuum_mean
end XuGap
