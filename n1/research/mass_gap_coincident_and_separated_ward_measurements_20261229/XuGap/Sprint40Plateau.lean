import XuGap.Sprint40AxialMinor
import XuGap.Sprint40WardHessian
import Mathlib.Topology.Instances.Complex

/-!
# Weighted fine Hessian on a Ward plateau

The two source coordinates are uncentered. The current pair can overlap
before weighting. The signed sum after weighting needs only the primary
clover-clover term when the weight misses the spectator. This statement
uses the original site-local bilinear correction, with every scalar
correction retained before normalization. The last theorem allows the
dimensions to grow at both stages. There is no entrywise limit of an
inverse matrix among its hypotheses.
-/

namespace XuGap.Sprint40

open Even4 Filter Topology

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

/-- Coefficients of a *single* original experiment. The order of the tags is
p, q, active current, opposite current. A and B are unmarked, U and V are
their marked responses in the same full source column. The factorization
is the unprojected source identity evaluated at two ordinary probes. -/
structure Probe (I E : Type) [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] where
  D : Read ℂ I
  s : ℂ
  z : ℂ
  w : ℂ
  hs : s * s = 1
  hz : z ≠ 0
  minors : AxialMinors D s
  A : Matrix E E ℂ
  B : Matrix E E ℂ
  U : Matrix E E ℂ
  V : Matrix E E ℂ
  p : I → E
  q : I → E
  inverse : A * B = 1
  marked : B * U + V * A = 0
  source : ∀ i,
    wedge (singlet z 0 (-(pairNumerator D + w)) 0) (singlet 1 s 0 (U (p i) (q i))) =
      singlet z (s * z) (-(pairNumerator D + w)) (fourNumerator D i - s * w)
  clover : I → ℂ
  bilinear : I → ℂ
  weight : I → ℂ
  split : ∀ i, piece D i = clover i - bilinear i
  away : ∀ i, weight i = 0 ∨ bilinear i = 0

namespace Probe

/-- Computed entirely from A, V and the test. -/
noncomputable def observed (P : Probe I E) : ℂ :=
  ∑ i : I, P.weight i * (P.s * (-(P.A * P.V * P.A)) (P.p i) (P.q i))

/-- Direct active-current reweighting in field order. -/
noncomputable def direct (P : Probe I E) : ℂ :=
  (∑ i : I, P.weight i * P.clover i) / P.z

theorem entry (P : Probe I E) (i : I) :
    P.s * (-(P.A * P.V * P.A)) (P.p i) (P.q i) =
      (P.clover i - P.bilinear i) / P.z := by
  rw [undoLegendre P.A P.B P.U P.V P.inverse P.marked, ← P.split]
  exact singletEntry P.minors P.z P.w P.hz P.hs i _ (P.source i)

theorem plateau (P : Probe I E) : P.observed = P.direct := by
  unfold observed direct
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.entry, ← mul_div_assoc]
  rcases P.away i with h | h <;> simp [h]

end Probe

/-- Equate the full weighted source trace with the derivative of the
original P/A ratio at the *cutoff limit* in a fixed box. The separate
derivative and energy identities are Vacuum (13) and (8). -/
theorem ratioReading {flux spin a m e r dr k vol : ℂ}
    (ha : a ≠ 0) (hflux : flux = m * spin) (he : e = -m / a)
    (hd : dr = -4 * k * vol * e * r) :
    a * spin * dr = 4 * k * vol * r * flux := by
  rw [hd, hflux, he]
  calc
    _ = (a * (-m / a)) * (-4 * spin * k * vol * r) := by ring
    _ = _ := by rw [mul_div_cancel₀ _ ha]; ring

/-- In this theorem d and n count the already selected periods and cutoff
depths. They are not unrestricted lattice sizes. The finite sum is taken
before the cutoff limit. The normalization factor a is the coefficient of
translation in the algebra. The input e → 0 is the independently selected
P/A energy statement. The collar difference alone has no such implication. -/
theorem selectedPlateau
    (rows cols : ℕ → ℕ → Fin 4 → ℕ)
    (P : ∀ d n μ, Probe (Fin (rows d n μ)) (Fin (cols d n μ)))
    (m a e : ℕ → ℂ) (spin a₀ M Mtilde : ℂ)
    (hspin : spin ≠ 0)
    (hbox : ∀ d, Tendsto (fun n => ∑ μ : Fin 4, (P d n μ).direct)
      atTop (𝓝 (m d * spin)))
    (ha : ∀ d, a d ≠ 0) (he : ∀ d, e d = -m d / a d)
    (hscale : Tendsto a atTop (𝓝 a₀)) (henergy : Tendsto e atTop (𝓝 0))
    (hread : Tendsto (fun d => m d * spin) atTop (𝓝 (M * spin)))
    (hcollar : (M - Mtilde) * spin = 0) :
    (∀ d, Tendsto (fun n => ∑ μ : Fin 4, (P d n μ).observed)
      atTop (𝓝 (m d * spin))) ∧
    Tendsto (fun d => m d * spin) atTop (𝓝 0) ∧ M = 0 ∧ Mtilde = 0 := by
  have hlim : Tendsto (fun d => m d * spin) atTop (𝓝 0) := by
    have h := (hscale.mul henergy).neg.mul (tendsto_const_nhds (x := spin))
    simp only [mul_zero, neg_zero, zero_mul] at h
    refine h.congr' (Eventually.of_forall fun d => ?_)
    rw [he, mul_div_cancel₀ _ (ha d), neg_neg]
  have hM := (mul_eq_zero.mp (tendsto_nhds_unique hread hlim)).resolve_right hspin
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hcollar).resolve_right hspin)
  refine ⟨?_, hlim, hM, heq.symm.trans hM⟩
  intro d
  simpa only [Probe.plateau] using hbox d

end XuGap.Sprint40

#print axioms XuGap.Sprint40.Probe.entry
#print axioms XuGap.Sprint40.Probe.plateau
#print axioms XuGap.Sprint40.ratioReading
#print axioms XuGap.Sprint40.selectedPlateau
