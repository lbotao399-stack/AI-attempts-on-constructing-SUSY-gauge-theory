import TargetWindowComparison.Zoom
import TargetWindowComparison.Mirror

/-! Independent coordinate changes of unit Jacobian at each insertion. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {m : ℕ}

structure Chart (m : ℕ) where
  z : Fin m → Space
  e : Fin m → Space ≃ₜ Space
  profile : ℕ → Fin m → Test
  preserves : ∀ i, MeasurePreserving (e i) volume volume
  evaluates : ∀ p i x, profile p i (e i x) = (weight p (z i) x : ℂ)

namespace Chart
variable (a : Chart m)

def positions (x : Fin m → Space) : Fin m → Space := fun i => a.e i (x i)

theorem continuous : Continuous a.positions :=
  continuous_pi fun i => (a.e i).continuous.comp (continuous_apply i)

theorem change (F : (Fin m → Space) → ℂ) :
    ∫ x, F (a.positions x) = ∫ y, F y := by
  let E := MeasurableEquiv.piCongrRight fun i => (a.e i).toMeasurableEquiv
  have e : MeasurePreserving E volume volume := volume_preserving_pi a.preserves
  exact e.integral_comp' F

theorem membership (p : ℕ) (i : Fin m) (x : Space) :
    a.e i x ∈ tsupport (a.profile p i) ↔ dist x (a.z i) ≤ width p := by
  have q : (a.profile p i) ∘ (a.e i) = (testAt p (a.z i) : Space → ℂ) :=
    funext fun u => a.evaluates p i u
  change x ∈ (a.e i) ⁻¹' tsupport (a.profile p i) ↔ _
  rw [← tsupport_comp_eq_preimage _ (a.e i),q,testAt_support,Metric.mem_closedBall]

theorem inside {x : Fin m → Space} (h : x ∈ Metric.closedBall a.z (1/4)) :
    a.positions x ∈ box (a.profile 0) := by
  rw [Metric.mem_closedBall,dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1/4)] at h
  intro i _
  apply (a.membership 0 i _).mpr
  simpa [width] using h i

def scaled (G : Points V) (s : Scales) (n : ℕ) (v : Fin m → V) (x : Fin m → Space) :=
  zoom G s n v (a.positions x)

def reads (G : Points V) (s : Scales) (v : ℕ → Fin m → V) (p n : ℕ) :=
  value G (word (v n) (tests s n (a.profile p)))

theorem sample_eq (G : Points V) (s : Scales) (v : ℕ → Fin m → V) (p n : ℕ) :
    a.reads G s v p n = sample p a.z (a.scaled G s n (v n)) := by
  rw [reads,zoom_value,← a.change,sample]
  apply integral_congr_ae
  filter_upwards with x
  simp only [positions,evaluates,density,Complex.ofReal_prod]
  rfl

theorem regular (h : Away G) {R : ℝ} (h0 : Layout R (a.profile 0)) (s : Scales)
    (n : ℕ) (v : Fin m → V) : Near a.z (a.scaled G s n v) := by
  apply continuousOn_const.mul
  refine (h m v).comp ((continuous_const_smul (s.r n)).comp a.continuous).continuousOn ?_
  intro x hx i k e
  exact h0.injective (a.inside hx) ((smul_right_injective _ (s.pos n).ne') e)

end Chart

end
end TargetReconstruction.ShortTest
