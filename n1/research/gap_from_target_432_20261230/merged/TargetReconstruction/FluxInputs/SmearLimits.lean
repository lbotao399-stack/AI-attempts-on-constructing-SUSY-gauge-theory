import TargetReconstruction.FluxInputs.SmearHeat

namespace TargetReconstruction.Flux.Smear
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors Recon
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

abbrev Z (k : ℕ) := Fin k → Fin 4 → ℂ
abbrev Family (V : Type) := ∀ n : ℕ, (Fin n → V) → Z n → ℂ

variable {k m : ℕ} {V : Type}

/-- The slot between the two outside lists. -/
def slot (k m : ℕ) : Fin (k + (m+1)) := Fin.natAdd k 0

/-- Place a letter between two lists. -/
def middle (l : Fin k → V) (u : V) (r : Fin m → V) : Fin (k + (m+1)) → V :=
  Fin.append l (Fin.cons u r)

/-- The point configuration in the one-field integral. -/
def pt (z : Z k) (w : Z m) (ε : ℝ) (x : E4) : Z (k + (m+1)) :=
  middle (Wedge.bra z) (up ε x) (upAll ε w)

/-- The one-field integrand without its test function. -/
def single (W : Family V) (l : Fin k → V) (r : Fin m → V) (P : V)
    (z : Z k) (w : Z m) (ε : ℝ) (x : E4) : ℂ :=
  W _ (middle l P r) (pt z w ε x)

/-- The two-field integrand without its test functions. -/
def pair (W : Family V) (l : Fin k → V) (r : Fin m → V) (P Q : V)
    (z : Z k) (w : Z m) (ε : ℝ) (x y : E4) : ℂ :=
  W _ (middle l P (Fin.cons Q r)) (Wedge.pt2 z w ε x y)

/-- A nonnegative common time increment preserves the pointed tube. -/
theorem shift_pos {z : Z k} (hz : z ∈ tubeP k) {ε : ℝ} (he : 0 ≤ ε) :
    upAll ε z ∈ tubeP k := shift_mem hz (t := (ε : ℂ) * I) (by simpa)

/-- The single insertion lies in the tube for positive spacing. -/
theorem pt_mem {z : Z k} {w : Z m} (hz : z ∈ tubeP k) (hw : w ∈ tubeP m)
    {ε : ℝ} (he : 0 < ε) (x : E4) : pt z w ε x ∈ tube (k + (m+1)) :=
  Pairing.pair_tube hz (step_mem hw x he)

/-- The single configuration depends continuously on its real point. -/
theorem pt_cont (z : Z k) (w : Z m) (ε : ℝ) : Continuous (pt z w ε) := by
  refine continuous_pi fun j => Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [pt, middle, Fin.append_left]; exact continuous_const
  · simp only [pt, middle, Fin.append_right]
    exact (continuous_apply i).comp (PointAux.continuous_step ε w)

variable {T : Theory} {κ : ℝ → Test}
  {A : ∀ k, (Fin k → T.L) → Z k → T.U.smooth}
  {W : Family T.L} (c : Recon.Core T) (hk : IsHeat κ) (a : PointField T κ A)
  (d : ∀ n v, Continues T v (W n v))
  (l : Fin k → T.L) (r : Fin m → T.L) (z : ℝ → Z k) (w : ℝ → Z m)
  (hz : ∀ ε, 0 < ε → z ε ∈ tubeP k) (hw : ∀ ε, 0 < ε → w ε ∈ tubeP m)
  {x y : T.U.smooth} (hx : Approaches T (fun ε => A k l (z ε)) x)
  (hy : Approaches T (fun ε => A m r (w ε)) y)

include c hk a d hz hw hx hy

/-- One smeared insertion converges between moving outside point vectors. -/
theorem one_limit (P : T.L) {f : Test} (cf : HasCompactSupport f) :
    Tendsto (fun ε => ∫ u, f u * single W (fun i => T.star (l i.rev)) r P (z ε) (w ε) ε u)
      (𝓝[>] 0) (𝓝 ⟪(x:T.H),(T.field P f y : T.H)⟫_ℂ) := by
  refine (hx.base.inner (((hy.field c P f).heat c hk).base)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have step := a.step m (Fin.cons P r) f cf ε he _ (hw ε he) (A k l (z ε))
  simp only [Fin.cons_zero, Fin.cons_succ] at step
  refine step.symm.trans (integral_congr_ae (Eventually.of_forall fun u => ?_))
  exact congrArg (f u * ·) (pointPairing T c κ hk A a W d k (m+1) l (Fin.cons P r)
    _ (hz ε he) _ (step_mem (hw ε he) u he))

/-- Two smeared insertions converge between moving outside point vectors. -/
theorem two_limit (P Q : T.L) {h f : Test} (ch : HasCompactSupport h) (cf : HasCompactSupport f) :
    Tendsto (fun ε => ∫ u, ∫ v, h u * f v *
      pair W (fun i => T.star (l i.rev)) r P Q (z ε) (w ε) ε u v)
      (𝓝[>] 0) (𝓝 ⟪(x:T.H),(T.field P h (T.field Q f y) : T.H)⟫_ℂ) := by
  have hq := (hy.field c Q f).heat c hk
  refine (hx.base.inner (((hq.field c P h).heat c hk).base)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have step := PairB.two_step c.laws a r P Q (hw ε he) ch cf he (A k l (z ε))
  refine step.symm.trans (integral_congr_ae (Eventually.of_forall fun u =>
    integral_congr_ae (Eventually.of_forall fun v => ?_)))
  exact congrArg (h u * f v * ·) (pointPairing T c κ hk A a W d k (m+1+1) l
    (Fin.cons P (Fin.cons Q r)) _ (hz ε he) _ (PairB.two_mem he (hw ε he) u v))

end
end TargetReconstruction.Flux.Smear
