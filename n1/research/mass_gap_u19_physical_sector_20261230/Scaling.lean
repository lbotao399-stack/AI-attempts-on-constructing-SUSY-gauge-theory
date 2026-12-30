import LatticeGap.Nonfree
import LatticeGap.Checks.Excited

/-! Four pairs on the time axis. Subtract component means after passing
to a common subsequence. The means need no uniform bound in the sector. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap Matrix
open scoped Topology InnerProductSpace
namespace PhysicalSector

/-- Entries of the two diagonal factors in LogRunning, including the
power of the distance on each leg. -/
def leg (d : ℝ) (p : Fin 6) : ℂ :=
  (d : ℂ)^3 * (![↑(Real.log (1 / d)), ↑(Real.log (1 / d)), 1, 1, 1, 1] : Fin 6 → ℂ) p

theorem leg_zero {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (p : Fin 6) :
    Tendsto (fun n => leg (r n) p) atTop (𝓝 0) := by
  have a : Tendsto (fun n => r n * Real.log (r n)) atTop (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).comp hr
  have b : Tendsto (fun n => (r n : ℂ)^3 * (Real.log (1 / r n) : ℂ)) atTop (𝓝 0) := by
    have c : Tendsto (fun n => -((r n)^2 * (r n * Real.log (r n)))) atTop (𝓝 0) := by
      simpa using ((hr.pow 2).mul a).neg
    have d := (Complex.continuous_ofReal.tendsto _).comp c
    rw [Complex.ofReal_zero] at d
    refine d.congr fun n => ?_
    simp only [Function.comp_apply, one_div, Real.log_inv, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have e : Tendsto (fun n => (r n : ℂ)^3) atTop (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto _).comp hr).pow 3
  simp at b
  fin_cases p <;> simp [leg] <;> assumption

theorem entry {d : ℝ} {G : Matrix (Fin 6) (Fin 6) ℂ} (p q : Fin 6) :
    ((d : ℂ)^6 • (logFactor d * G * logFactor d)) p q = leg d p * leg d q * G p q := by
  simp only [Matrix.smul_apply, smul_eq_mul, logFactor, twoFour, mul_diagonal, diagonal_mul, leg]
  ring

/-- The time pairs in LogRunning, in the same order. -/
def firstTime (r : ℝ) : Fin 4 → ℝ := ![0, r, 0, r]
def lastTime (r s : ℝ) : Fin 4 → ℝ := ![2*r, 2*r, r+s, r+s]
def distance (r s : ℝ) : Fin 4 → ℝ := ![r, r, r, s]
def target (M : Matrix (Fin 6) (Fin 6) ℂ) : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ :=
  ![(1 / 64 : ℂ) • M, M, M, M]

theorem time_lt {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (i : Fin 4) :
    firstTime r i < lastTime r s i := by
  fin_cases i <;> simp [firstTime, lastTime] <;> linarith

theorem distance_zero {r s : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 0)) (i : Fin 4) :
    Tendsto (fun n => distance (r n) (s n) i) atTop (𝓝 0) := by
  fin_cases i <;> simp [distance] <;> first | exact hr | exact hs

def along (x y : ℝ) := euclid ![timePoint x, timePoint y]

theorem centred_limit {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    {G : ℕ → Matrix (Fin 6) (Fin 6) ℂ} {M : Matrix (Fin 6) (Fin 6) ℂ}
    (h : ∀ p q, Tendsto (fun n => leg (d n) p * leg (d n) q * G n p q) atTop (𝓝 (M p q)))
    (m : Fin 6 → ℂ) :
    Tendsto (fun n => (d n : ℂ)^6 • (logFactor (d n) *
      (Matrix.of fun p q => G n p q - m p * m q) * logFactor (d n))) atTop (𝓝 M) := by
  refine tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr fun q => ?_
  have a := ((leg_zero hd p).mul (leg_zero hd q)).mul_const (m p * m q)
  rw [zero_mul, zero_mul] at a
  have b := (h p q).sub a
  rw [sub_zero] at b
  exact b.congr fun n => by rw [entry, Matrix.of_apply, mul_sub]

theorem running_of_raw {T : Theory} (hw : Wightman T) {V : Fin 6 → T.L}
    (hv : ∀ p, V p ∈ T.dim 6)
    {W : Fin 6 → Fin 6 → (Fin 2 → Fin 4 → ℂ) → ℂ}
    (hc : ∀ p q, Continues T ![V p, V q] (W p q))
    {r s : ℕ → ℝ} (hr : ∀ n, 0 < r n ∧ r n < 1) (hs : ∀ n, 0 < s n ∧ s n < 1)
    (h0 : Tendsto r atTop (𝓝 0)) (h1 : Tendsto s atTop (𝓝 0))
    (ratio : Tendsto (fun n => Real.log (1 / r n) / Real.log (1 / s n)) atTop (𝓝 (1 / 2)))
    {M : Matrix (Fin 6) (Fin 6) ℂ} (det : M.det ≠ 0) (comm : ∀ b, twoFour b * M = M * twoFour b)
    (h : ∀ i p q, Tendsto (fun n => leg (distance (r n) (s n) i) p *
      leg (distance (r n) (s n) i) q *
      W p q (along (firstTime (r n) i) (lastTime (r n) (s n) i))) atTop (𝓝 (target M i p q))) :
    LogRunning T := by
  choose m hm using fun p => vacuum_value hw (V p)
  have t (i : Fin 4) := centred_limit (distance_zero h0 h1 i)
    (G := fun n => Matrix.of fun p q =>
      W p q (along (firstTime (r n) i) (lastTime (r n) (s n) i)))
    (M := target M i) (h i) m
  exact ⟨V, fun p q z => W p q z - m p * m q, r, s, M, hv,
    fun p q => (hc p q).connected (hm p) (hm q), hr, hs, h0, ratio, det, comm, t 0, t 1, t 2, t 3⟩

#print axioms PhysicalSector.leg
#print axioms PhysicalSector.leg_zero
#print axioms PhysicalSector.entry
#print axioms PhysicalSector.firstTime
#print axioms PhysicalSector.lastTime
#print axioms PhysicalSector.distance
#print axioms PhysicalSector.target
#print axioms PhysicalSector.time_lt
#print axioms PhysicalSector.distance_zero
#print axioms PhysicalSector.along
#print axioms PhysicalSector.centred_limit
#print axioms PhysicalSector.running_of_raw
end PhysicalSector
