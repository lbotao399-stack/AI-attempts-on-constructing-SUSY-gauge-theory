import ChargeLimit.FluxEdges

/-! The weak sign convention. The full even test has two equal
contributions. Its pairing with g·df is minus the outward flux. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {a b c e : ℝ} {P H : ℝ → ℝ}

def trace (c : ℝ) (P : ℝ → ℝ) (t : ℝ) := c + ∫ u in (0:ℝ)..t, P u

@[simp] lemma trace_zero (c : ℝ) (P : ℝ → ℝ) : trace c P 0 = c := by simp [trace]

lemma trace_deriv (h : Continuous P) (c t : ℝ) :
    HasDerivAt (trace c P) (P t) t := by
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt).const_add c

lemma trace_cont (h : Continuous P) (c : ℝ) : Continuous (trace c P) :=
  continuous_iff_continuousAt.mpr fun t => (trace_deriv h c t).continuousAt

def response (f P : ℝ → ℝ) (a b : ℝ) := 2 * (edge f a b +
  ∫ x in (0:ℝ)..b, P x * shelf a b x)

lemma response_trace (h : Continuous P) (ha : 0 < a) (hab : a < b) :
    response (trace c P) P a b = -(2*c) := by
  have hd := (shelf_smooth a b).differentiable (by simp)
  have hi : Continuous (fun x => P x * shelf a b x) := h.mul (shelf_smooth a b).continuous
  have hj : Continuous (fun x => trace c P x * deriv (shelf a b) x) := (trace_cont h c).mul (shelf_deriv a b)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun x _ => (trace_deriv h c x).mul (hd x).hasDerivAt)
    ((hi.add hj).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    Pi.mul_apply,Pi.mul_apply,shelf_zero hab le_rfl,shelf_one hab le_rfl] at he
  have hu : (∫ x in (0:ℝ)..a, P x * shelf a b x) = ∫ x in (0:ℝ)..a, P x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le ha.le] at hx
    rw [shelf_one hab hx.2,mul_one]
  rw [response,edge,← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable 0 a) (hi.intervalIntegrable a b),hu]
  simp only [trace] at he ⊢
  linarith only [he]

/-- f need only be continuous on positive times. The side term P is
read away from the origin. Φ is the full outward flux. -/
structure Shells (f P : ℝ → ℝ) (Φ : ℝ) : Prop where
  open_cont : ContinuousOn f (Ioi 0)
  side : Continuous P
  weak : ∀ a b, 0 < a → a < b → response f P a b = -Φ

theorem Shells.readout {Φ : ℝ} (q : Shells f P Φ) (ht : 0 < t) :
    trace (Φ/2) P t = f t := by
  apply edge_unique (trace_cont q.side (Φ/2)).continuousOn q.open_cont _ ht
  intro a b ha hab
  have he := response_trace (c:=Φ/2) q.side ha hab
  have hx := q.weak a b ha hab
  unfold response at he hx
  linarith only [he,hx]

end ChargeLimit.VacuumSign
