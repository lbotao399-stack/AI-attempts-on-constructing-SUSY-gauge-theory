import ChargeLimit.AnomalyPull
import ChargeLimit.SchwartzShift

/-! Strong differentiation of linear changes of variables. The
test path need only have the stated derivative pointwise, plus
continuity in Schwartz topology for the differentiated tests. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}
open MeasureTheory

structure Flow (U : ℝ → Test → Test) (v : EndTest) : Prop where
  zero : ∀ f, U 0 f = f
  cont : ∀ f, Continuous fun t => U t f
  point : ∀ f t u, HasDerivAt (fun s => U s f u) (U t (v f) u) t

variable {U : ℝ → Test → Test} {v : EndTest}

lemma Flow.integral (h : Flow U v) (f : Test) (t : ℝ) (u : X) :
    (U t f - f) u = ∫ s in (0:ℝ)..t, U s (v f) u := by
  have hc : Continuous (fun s => U s (v f) u) :=
    continuous_iff_continuousAt.mpr fun s => (h.point (v f) s u).continuousAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun s => U s f u) (f':=fun s => U s (v f) u)
    (fun s _ => h.point f s u) (hc.intervalIntegrable 0 t)
  rw [h.zero] at he
  exact he.symm

theorem Flow.derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (h : Flow U v) (L : Test →L[ℂ] F) (f : Test) (t : ℝ) :
    HasDerivAt (fun s => L (U s f)) (L (U t (v f))) t := by
  let G := fun s => U s (v f)
  have hc : Continuous G := h.cont _
  have hl := L.continuous.comp hc
  have hd := intervalIntegral.integral_hasDerivAt_right (hl.intervalIntegrable 0 t)
    (hl.stronglyMeasurableAtFilter _ _) hl.continuousAt
  have he (x : ℝ) : L (U x f) = L f + ∫ s in (0:ℝ)..x, L (G s) := by
    rw [apply_interval G hc _ _ _ (h.integral f x) L,map_sub,add_sub_cancel]
  simp_rw [he]
  exact hd.const_add (L f)

end ChargeLimit.Anomaly
