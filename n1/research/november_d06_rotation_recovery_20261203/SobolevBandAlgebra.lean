import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! D06 R96. Algebraic and elementary norm consequences only, not a
formal proof of the lattice Sobolev inequality, the Wilson Gibbs-law input,
mass selection, or the full D06 physical limit. -/
namespace D06R96

/-- Applies to the transported vector including any AP seam phase/sign. -/
theorem diamagneticEdge {E : Type*} [NormedAddCommGroup E] (a b transported : E)
    (h : ‖transported‖ = ‖b‖) : |‖a‖ - ‖b‖| ≤ ‖a - transported‖ := by
  rw [← h]; exact abs_norm_sub_norm_le a transported

/-- Real-part band bound for D=m+W+K after skew cancellation.
No commutation of W with the spectral projector is needed. -/
theorem energyOnBand {energy realPart m n s b : ℝ} (hn : 0 ≤ n)
    (he : energy = realPart - m * n) (hd : realPart ≤ (2*s)*n)
    (hm : -m ≤ b*s) : energy ≤ ((2+b)*s)*n := by
  have hx := mul_le_mul_of_nonneg_right hm hn
  rw [he]; nlinarith

/-- Operator-level source identity, keeping the left and right multipliers ordered. -/
theorem trueBandMismatch {R : Type*} [Ring R] (p h g e : R) (hc : p*h=h*p) :
    p*((h*g-1)*e)=h*p*g*e-p*e := by
  calc
    _ = (p*h)*g*e-p*e := by noncomm_ring
    _ = _ := by rw [hc]

/-- A cross term between disjoint spectral projections vanishes against
the true inverse since the latter commutes with the projections. -/
theorem noCrossBand {R : Type*} [Ring R] (p q h : R) (hc : p*h=h*p)
    (hz : p*q=0) : p*h*q=0 := by rw [hc,mul_assoc,hz,mul_zero]

/-- Dual estimate: insert the normalized self-adjoint projected input;
this scalar step handles a zero projector image as well. -/
theorem dualNormStep {u A : ℝ} (hA : 0 ≤ A) (h : u*u ≤ A*u) : u ≤ A := by
  by_contra! hh
  have hu : 0 < u := lt_of_le_of_lt hA hh
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right hh hu)

/-- If the high-band gain is q=1/t, where t=2p, the near
four-dimensional shell is strictly summable toward its outer radius. -/
theorem nearShell (q : ℚ) (hq : q ≤ 1/2) :
    0 < 4 - (4/3)*(2+q) ∧ (3/4)*(4-(4/3)*(2+q))=1-q := by
  constructor <;> linarith

theorem farShell (q : ℚ) (hq : 0<q) :
    4-2*(2+q)<0 ∧ (4-2*(2+q))/2 = -q := by
  constructor <;> linarith

/-- At R=s^(-1/2), exponents in both norm bounds coincide;
squaring the norm doubles the gain. -/
theorem cutoffGain (q : ℚ) :
    1/2-(1-q)/2=q/2 ∧ 2*(q/2)=q := by constructor <;> ring

/-- Sequence of discounted dyadic bands, with a bound independent of length. -/
def geom (r : ℝ) : ℕ → ℝ | 0 => 0 | n+1 => geom r n + r^n

theorem geomExact (r : ℝ) (n : ℕ) :
    (1-r)*geom r n=1-r^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih => rw [geom,mul_add,ih,pow_succ]; ring

theorem geomBound (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ) :
    geom r n ≤ 1/(1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr')).2
  rw [mul_comm,geomExact]; linarith [pow_nonneg hr n]

/-- If S=β^-x, 1-x(1-q) is the decay exponent of the high part. -/
theorem balance (q : ℚ) (hq : q < 1) :
    1-(1/(2-q))*(1-q)=1/(2-q) := by
  have h : (2-q)≠0 := by linarith
  field_simp; ring

theorem rawEndpoints :
    (1/(2-1/(2*(1:ℚ)))=2/3) ∧
    (1/(2-1/(2*(3/2:ℚ)))=3/5) := by norm_num

/-- Parameterize 1/p' strictly above 1/3: the interpolation loss
can be made arbitrarily small; the endpoint p'=3 is not asserted. -/
theorem varianceInterpolation (d : ℚ) (hd : d < 1/6) :
    let w := (1/6-d)/(1/3-d)
    w*(2/3)+(1-w)*(1/3+d)=1/2 ∧
    2*(w*(3/5)+(1-w)*(1/2))=11/10-d/(10*(1/3-d)) := by
  dsimp
  have h : (1/3-d)≠0 := by linarith
  have hz : (1-d*3)≠0 := by linarith
  constructor <;> field_simp [h] <;> ring_nf

theorem downstreamExponents (η : ℚ) :
    (1-2/3:ℚ)=1/3 ∧ (11/10-1/3:ℚ)=23/30 ∧
    1/3-4*(1/12+η) = -4*η := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  ring

#print axioms diamagneticEdge
#print axioms energyOnBand
#print axioms trueBandMismatch
#print axioms noCrossBand
#print axioms dualNormStep
#print axioms nearShell
#print axioms farShell
#print axioms cutoffGain
#print axioms geomExact
#print axioms geomBound
#print axioms balance
#print axioms rawEndpoints
#print axioms varianceInterpolation
#print axioms downstreamExponents
end D06R96
