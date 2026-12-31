import TargetWindowComparison.Average
import TargetWindowComparison.Frame
import TargetWindowComparison.Split
import TargetShortDistance.Basis

/-! Keep the reflected distance fixed through the cutoff limit, then let it increase. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

def stages : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

theorem staged {P : ℕ × ℕ → Prop} :
    (∀ᶠ r in stages, P r) ↔ ∀ᶠ k in atTop, ∀ᶠ n in atTop, P (k,n) :=
  Filter.eventually_curry_iff

theorem cutoff : Tendsto (fun r : ℕ × ℕ => r.2) stages atTop := by
  refine tendsto_def.mpr fun s hs => ?_
  exact staged.mpr (Eventually.of_forall fun _ => hs)

theorem distance : Tendsto (fun r : ℕ × ℕ => r.1) stages atTop := by
  refine tendsto_def.mpr fun s hs => ?_
  exact staged.mpr ((show ∀ᶠ n in atTop, n ∈ s from hs).mono fun _ h => Eventually.of_forall fun _ => h)

def separation (R : ℝ) (k : ℕ) : ℝ := 2 * R + 1 + k

theorem larger (R : ℝ) (k : ℕ) : 2 * R < separation R k := by
  unfold separation
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- A fixed distance need not have any limit in the cutoff variable. -/
theorem settle_stages {s : Scales} {R : ℝ} {w : ℕ → Word V} {a : ℂ}
    (hw : ∀ n, Slab (R * s.r n) (w n))
    (m : Tendsto (fun n => value G (w n)) atTop (𝓝 a))
    (t : Tendsto (fun r : ℕ × ℕ => value G (echo o s R w r.1 r.2))
      stages (𝓝 (conj a * a))) : Settles o G w a := by
  refine ⟨m,?_⟩
  intro ε hp
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq] at t
  have h := (Complex.continuous_re.continuousAt.tendsto.comp t).eventually
    (gt_mem_nhds (lt_add_of_pos_right (‖a‖^2) hp))
  obtain ⟨k,hk⟩ := (staged.mp h).exists
  filter_upwards [hk] with n hn
  exact ⟨echo o s R w k n,(hw n).double o (gap_gt s R k n),hn.le⟩

end
end TargetReconstruction.ShortTest
