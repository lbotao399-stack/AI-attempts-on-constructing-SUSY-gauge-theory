import SectorGap.Window

/-!
# An analytic common subtraction from a zero-free factor

Conjugation on both sides preserves holomorphy. Symmetrizing the
logarithm makes the subtraction real on the axis, without choosing
or transporting a pointwise branch of the complex logarithm.
-/

noncomputable section
open Metric Set Filter Recon.Moment
open scoped ComplexConjugate Topology
namespace SectorGap.SymmetricLog

variable {R : ℝ} {f : ℂ → ℂ}

def mirror (f : ℂ → ℂ) (z : ℂ) := conj (f (conj z))

theorem reflects {z : ℂ} (hz : z ∈ ball (0:ℂ) R) : conj z ∈ ball (0:ℂ) R := by
  rwa [mem_ball_zero_iff,Complex.norm_conj,← mem_ball_zero_iff]

theorem regular (d : DifferentiableOn ℂ f (ball 0 R)) :
    DifferentiableOn ℂ (mirror f) (ball 0 R) := by
  intro z hz
  have t : Tendsto (conj : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(Complex.continuous_conj.tendsto z).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w h
    exact fun e => h (by simpa using congrArg (conj : ℂ → ℂ) e)
  have u := (d.differentiableAt (isOpen_ball.mem_nhds (reflects hz))).hasDerivAt
  have a : HasDerivAt (mirror f) (conj (deriv f (conj z))) z := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((Complex.continuous_conj.tendsto _).comp
      ((hasDerivAt_iff_tendsto_slope.mp u).comp t)).congr fun w => ?_
    simp [Function.comp_apply,slope_def_field,mirror]
  exact a.differentiableAt.differentiableWithinAt

theorem symmetric {l r : ℝ} (lo : 0 ≤ l) (lt : l < r) (hi : r ≤ R/8)
    (d : DifferentiableOn ℂ f (ball 0 R))
    (p : ∀ x ∈ Icc l r, (f x).im = 0) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    f (conj z) = conj (f z) := by
  have e : EqOn f (mirror f) (ball 0 R) := by
    refine Multiplier.extend lo lt hi d (regular d) (fun x hx => ?_)
    simp [mirror,Complex.ext_iff,p x hx]
  have b := e (reflects hz)
  simpa only [mirror,Complex.conj_conj] using b

/-- A logarithm with the correct real part everywhere on the disk.
Only a single real logarithm is used at the basepoint. -/
theorem lift (p : 0 < R) (d : DifferentiableOn ℂ f (ball 0 R))
    (nz : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 R) ∧
      ∀ z ∈ ball (0:ℂ) R, Real.exp (L z).re = ‖f z‖ := by
  obtain ⟨F,F0,hF⟩ := primitive ((d.deriv isOpen_ball).div d nz)
  have m : (0:ℂ) ∈ ball (0:ℂ) R := mem_ball_self p
  have dv {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
      HasDerivAt (fun w => f w * Complex.exp (-F w)) 0 z := by
    have k := (d.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.mul
      (hF z hz).neg.cexp
    convert k using 1
    have := nz z hz
    field_simp
    ring
  refine ⟨fun z => F z + Real.log ‖f 0‖,DifferentiableOn.add
    (fun z hz => (hF z hz).differentiableAt.differentiableWithinAt) (differentiableOn_const _),?_⟩
  intro z hz
  have b := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) R).isPreconnected
    (fun z hz => (dv hz).differentiableAt.differentiableWithinAt) (fun z hz => (dv hz).deriv) hz m
  have c : f z * Complex.exp (-F z) = f 0 := by simpa [F0] using b
  rw [Complex.add_re,Complex.ofReal_re,Real.exp_add,Real.exp_log (norm_pos_iff.mpr (nz _ m)),
    ← c,norm_mul,Complex.norm_exp,Complex.neg_re,Real.exp_neg]
  field_simp

structure Price (R : ℝ) (f : ℂ → ℂ) where
  W : ℂ → ℂ
  hol : DifferentiableOn ℂ W (ball 0 R)
  real : ∀ x : ℝ, (W x).im = 0
  eq : ∀ z ∈ ball (0:ℂ) R, Real.exp (W z).re ^ 2 = ‖f z‖ * ‖f (conj z)‖

theorem exists_price (p : 0 < R) (d : DifferentiableOn ℂ f (ball 0 R))
    (nz : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0) : Nonempty (Price R f) := by
  obtain ⟨L,dl,e⟩ := lift p d nz
  refine ⟨⟨fun z => (L z + mirror L z) / 2,(dl.add (regular dl)).div_const _,
    fun x => ?_,fun z hz => ?_⟩⟩
  · simp [mirror,div_eq_mul_inv]
  · have re : ((L z + mirror L z) / 2).re = ((L z).re + (L (conj z)).re)/2 := by
      simp [mirror,div_eq_mul_inv]
    rw [re,pow_two,← Real.exp_add,add_halves,Real.exp_add,e z hz,e _ (reflects hz)]

theorem Price.on_real (P : Price R f) {x : ℝ} (hx : (x:ℂ) ∈ ball (0:ℂ) R) :
    Real.exp (P.W x).re = ‖f x‖ := by
  have t := P.eq _ hx
  rw [Complex.conj_ofReal,← pow_two] at t
  exact (sq_eq_sq₀ (Real.exp_pos _).le (norm_nonneg _)).mp t

end SectorGap.SymmetricLog

#print axioms SectorGap.SymmetricLog.reflects
#print axioms SectorGap.SymmetricLog.regular
#print axioms SectorGap.SymmetricLog.symmetric
#print axioms SectorGap.SymmetricLog.lift
#print axioms SectorGap.SymmetricLog.exists_price
#print axioms SectorGap.SymmetricLog.Price.on_real
