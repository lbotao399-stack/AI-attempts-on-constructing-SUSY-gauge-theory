import ScalarCentering.Bounds

/-! Sufficient profile conditions in physical coordinates. -/
namespace ScalarCentering
open Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} [NeZero n] {a W H : ℝ} {f : Point → E}

/-- `J k` is the pure order-k partial, for a single fixed axis. -/
structure PureJet (d : ℝ) (r : ℕ) (f : Point → E) (i : Axis) where
  J : ℕ → Point → E
  start : J 0 = f
  periodic : ∀ k ≤ r, OnTorus d (J k)
  next : ∀ k < r, ∀ x t, HasDerivAt (fun s => J k (x + step i s)) (J (k+1) (x + step i t)) t

noncomputable def onLine {r : ℕ} {i : Axis} (J : PureJet (n * a) r f i)
    (x : Point) (k : ℕ) (t : ℝ) : E := gridSum n a (J.J k) (x + step i t)

theorem period_line {r : ℕ} {i : Axis} (J : PureJet (n * a) r f i)
    (x : Point) (k : ℕ) (hk : k ≤ r) : Periodic (onLine J x k) a :=
  torus_line (grid_period (J.periodic k hk)) x i

omit [NeZero n] in
theorem derivative_line {r : ℕ} {i : Axis} (J : PureJet (n * a) r f i)
    (x : Point) (k : ℕ) (hk : k < r) (t : ℝ) :
    HasDerivAt (onLine J x k) (onLine J x (k+1) t) t :=
  grid_derivative i (J.next k hk) n a x t

/-- Five pure derivatives suffice with constant uniform in n. -/
theorem smooth_grid (ha : 0 < a) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (prof : ∀ i, ∃ J : PureJet (n * a) 5 f i,
      Localized (n * a) W (J.J 5) ∧ ∀ u, ‖J.J 5 u‖ ≤ H) :
    Variation a (4 * ((W + a) ^ 4 * H * a ^ 4)) (gridSum n a f) := by
  refine four_axes (by positivity) ?_
  intro x i t
  obtain ⟨J, hs, hv⟩ := prof i
  have h := five_derivatives (J := onLine J x) ha
    (fun k hk => period_line J x k (by omega))
    (fun k hk => derivative_line J x k (by omega))
    (fun _ => grid_bound ha hW hs hv _) 0 t
  simpa only [onLine, J.start, step, Pi.single_zero, add_zero, sub_zero] using h

/-- A modulus at just the mesh size, without mixed derivatives. -/
theorem modulus_grid (ha : 0 < a) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (prof : ∀ i, ∃ J : PureJet (n * a) 3 f i,
      Localized (n * a) W (J.J 3) ∧ ∀ u, Osc a H (fun t => J.J 3 (u + step i t))) :
    Variation a (4 * (2 * (W + a) ^ 4 * H * a ^ 2)) (gridSum n a f) := by
  refine four_axes (by positivity) ?_
  intro x i t
  obtain ⟨J, hs, ho⟩ := prof i
  have h := jet_difference (J := onLine J x) ha 2
    (fun k hk => period_line J x k (by omega))
    (fun k hk => derivative_line J x k (by omega))
    (grid_osc ha hW hs i ho x) 0 t
  simpa only [onLine, J.start, step, Pi.single_zero, add_zero, sub_zero] using h

end ScalarCentering

#print axioms ScalarCentering.period_line
#print axioms ScalarCentering.derivative_line
#print axioms ScalarCentering.smooth_grid
#print axioms ScalarCentering.modulus_grid
