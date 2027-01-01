import TargetStressTransfer.Linearity

/-! Continuity in the test of each ordered reading follows from the original energy bounds, including the energy loss at the outer insertion. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
variable {κ : ℝ → GoT.Test}
local notation "Field" => Module.End ℂ U.smooth
theorem test_converges {Φ : GoT.Test →ₗ[ℂ] Field} (h : Recon.Bounded U Φ)
    (v : U.smooth) (k : ℕ) :
    Continuous (fun f : GoT.Test => (U.energy k (Φ f v) : H)) := by
  obtain ⟨N,t⟩ := h.bound
  obtain ⟨C,S,b⟩ := t k
  let s := S.sup (schwartzSeminormFamily ℂ E4 ℂ)
  have sc : Continuous s := Seminorm.continuous_finsetSup
    fun i _ => (schwartz_withSeminorms ℂ E4 ℂ).continuous_seminorm i
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have a : Tendsto (fun g => C * s (g - f) * ‖(U.energy (k+N) v : H)‖) (𝓝 f) (𝓝 0) := by
    have l := ((sc.comp (continuous_id.sub (continuous_const (y := f)))).tendsto f).const_mul C
    simpa [Function.comp_def] using l.mul_const ‖(U.energy (k+N) v : H)‖
  refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) a
  have r := b (g-f) v
  rw [map_sub,LinearMap.sub_apply,map_sub] at r
  exact r

theorem outer_continuous {Φ : GoT.Test → Field} (h : Recon.Bounded U Φ)
    (b : GoT.Test) {v : GoT.Test → U.smooth}
    (hv : ∀ k, Continuous (fun g => (U.energy k (v g) : H))) :
    Continuous (fun g => (Φ b (v g) : H)) := by
  obtain ⟨N,t⟩ := h.bound
  obtain ⟨C,S,bound⟩ := t 0
  let c := C * S.sup (schwartzSeminormFamily ℂ E4 ℂ) b
  have a (w : U.smooth) : ‖(Φ b w : H)‖ ≤ c * ‖(U.energy N w : H)‖ := by
    simpa only [energy,pow_zero,Module.End.one_apply,zero_add] using bound b w
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have z := (tendsto_iff_norm_sub_tendsto_zero.mp ((hv N).tendsto f)).const_mul c
  rw [mul_zero] at z
  refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) z
  have r := a (v g - v f)
  rw [map_sub,map_sub] at r
  exact r

def evalField {Φ : GoT.Test →ₗ[ℂ] Field} (h : Recon.Bounded U Φ)
    (v : U.smooth) : GoT.Test →L[ℂ] H where
  toFun g := Φ g v
  map_add' := by intros; rw [map_add]; rfl
  map_smul' := by intros; rw [map_smul]; rfl
  cont := by
    simpa only [energy,pow_zero,Module.End.one_apply] using test_converges U h v 0

def pairField {Φ : GoT.Test → Field} {Ψ : GoT.Test →ₗ[ℂ] Field}
    (h : Recon.Bounded U Φ) (b : Recon.Bounded U Ψ)
    (f : GoT.Test) (v : U.smooth) : GoT.Test →L[ℂ] H where
  toFun g := Φ f (Ψ g v)
  map_add' := by intros; rw [map_add,LinearMap.add_apply,map_add]; rfl
  map_smul' := by intros; rw [map_smul,LinearMap.smul_apply,map_smul]; rfl
  cont := outer_continuous U h f (v := fun g => Ψ g v) (test_converges U b v)

def directional (μ : Fin 4) : GoT.Test →L[ℂ] GoT.Test :=
  (SchwartzMap.evalCLM ℂ E4 ℂ (axis μ)).comp (SchwartzMap.fderivCLM ℂ E4 ℂ)

theorem directional_apply (μ : Fin 4) (f : GoT.Test) :
    directional μ f = diff μ f := by rfl

end
end TargetStressTransfer

#print axioms TargetStressTransfer.test_converges
#print axioms TargetStressTransfer.outer_continuous
#print axioms TargetStressTransfer.evalField
#print axioms TargetStressTransfer.pairField
#print axioms TargetStressTransfer.directional
#print axioms TargetStressTransfer.directional_apply
