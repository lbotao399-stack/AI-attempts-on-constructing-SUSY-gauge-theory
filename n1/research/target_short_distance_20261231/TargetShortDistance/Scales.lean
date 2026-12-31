import TargetShortDistance.Double
import TargetShortDistance.Limit

/-! Two successive limits, using actual translates of the reversed reflected word. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

structure Scales where
  r : ℕ → ℝ
  pos : ∀ n, 0 < r n
  zero : Tendsto r atTop (𝓝 0)

def gap (s : Scales) (R : ℝ) (k n : ℕ) : ℝ := (2 * R + 1 + k) * s.r n

theorem gap_gt (s : Scales) (R : ℝ) (k n : ℕ) : 2 * (R * s.r n) < gap s R k n := by
  rw [gap,← mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) (s.pos n)

def echo (o : Ops V) (s : Scales) (R : ℝ) (w : ℕ → Word V) (k n : ℕ) : Word V :=
  twice o (gap s R k n) (w n)

/-- A fixed finite distance in units of r. No choice of words is involved. -/
structure Bounds (o : Ops V) (G : Points V) (s : Scales) (R : ℝ)
    (w : ℕ → Word V) (a : ℂ) : Prop where
  mean : Tendsto (fun n => value G (w n)) atTop (𝓝 a)
  upper : ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
    ∀ k, ∀ ε > 0, ∀ᶠ n in atTop, (value G (echo o s R w k n)).re ≤ ‖a‖^2 + E k + ε

variable {s : Scales} {R : ℝ} {w : ℕ → Word V} {a : ℂ}

theorem Bounds.settles (h : Bounds o G s R w a) (hw : ∀ n, Slab (R * s.r n) (w n)) :
    Settles o G w a := by
  obtain ⟨E,e,b⟩ := h.upper
  refine Comparison.settles ⟨h.mean,fun k => ‖a‖^2 + E k,?_,fun k => ⟨echo o s R w k,?_,b k⟩⟩
  · simpa using (tendsto_const_nhds (x := ‖a‖^2)).add e
  · exact Eventually.of_forall fun n => (hw n).double o (gap_gt s R k n)

theorem bounds_of_limits {L : ℕ → ℂ}
    (h : Tendsto (fun n => value G (w n)) atTop (𝓝 a))
    (e : Tendsto (fun k => (L k).re) atTop (𝓝 (‖a‖^2)))
    (b : ∀ k, Tendsto (fun n => value G (echo o s R w k n)) atTop (𝓝 (L k))) :
    Bounds o G s R w a := by
  refine ⟨h,fun k => (L k).re - ‖a‖^2,?_,fun k ε hp => ?_⟩
  · have he := e.sub (tendsto_const_nhds (x := ‖a‖^2))
    rw [sub_self] at he
    exact he
  filter_upwards [(Complex.continuous_re.continuousAt.tendsto.comp (b k)).eventually (gt_mem_nhds (lt_add_of_pos_right (L k).re hp))] with n hn
  change (value G (echo o s R w k n)).re < (L k).re + ε at hn
  linarith

end
end TargetReconstruction.ShortTest
