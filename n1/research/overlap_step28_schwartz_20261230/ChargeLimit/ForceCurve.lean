import ChargeLimit.ForceCollar
import ChargeLimit.ForceGlaeser

/-! Finite velocity and differentiated collar estimates along the actual
Pauli orbit. Both constants are independent of the loop and period. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

def slope (f : ℝ → SU2) := _root_.deriv (fun t => tr (f t)) 0
def rate (f : ℝ → SU2) (t : ℝ) := speed (tr (f 0)) (slope f) t

namespace Orbit
variable {f : ℝ → SU2} (h : Orbit a f)

@[simp] lemma start (f : ℝ → SU2) : rate f 0 = slope f := by simp [rate,speed]

include h

lemma sinusoid :
    |slope f| ≤ 2 * chord (f 0) ∧ (fun t => tr (f t)) = wave (tr (f 0)) (slope f) := by
  obtain ⟨d,hd,e⟩ := sine h
  have k : slope f = d := by
    rw [slope,funext e,(wave_deriv _ _ _).deriv]
    simp [speed]
  rw [k]
  exact ⟨hd,funext e⟩

lemma dt (t : ℝ) : HasDerivAt (fun s => tr (f s)) (rate f t) t := by
  rw [h.sinusoid.2]
  exact wave_deriv _ _ _

lemma ddt (t : ℝ) : HasDerivAt (rate f) (-(tr (f t))) t := by
  have k : tr (f t) = _ := congrFun h.sinusoid.2 t
  rw [k]
  exact speed_deriv _ _ _

lemma bounded (t : ℝ) : |rate f t| ≤ 2 := by
  rw [rate,speed_eq,← h.sinusoid.2]
  exact tr_bound _

end Orbit

variable {c : SU2 → ℝ}

namespace Collar
variable (K : Collar c) {f : ℝ → SU2}

def speed (f : ℝ → SU2) (t : ℝ) := _root_.deriv K.k (tr (f t)) * rate f t
def accel (f : ℝ → SU2) (t : ℝ) :=
  _root_.deriv (_root_.deriv K.k) (tr (f t)) * rate f t * rate f t +
    _root_.deriv K.k (tr (f t)) * -(tr (f t))

include K in
lemma ds (h : Orbit a f) (t : ℝ) :
    HasDerivAt (fun u => c (f u)) (K.speed f t) t := by
  simp only [K.eq]
  exact (K.d _).comp t (h.dt t)

lemma dds (h : Orbit a f) (t : ℝ) :
    HasDerivAt (K.speed f) (K.accel f t) t :=
  ((K.dd _).comp t (h.dt t)).mul (h.ddt t)

lemma accel_bound (h : Orbit a f) (t : ℝ) : K.accel f t ≤ 6*K.C := by
  refine le_of_abs_le ((abs_add_le _ _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_neg]
  calc
    _ ≤ K.C * 2 * 2 + K.C * 2 := by
      have hc := K.pos
      gcongr
      · exact K.second _
      · exact h.bounded t
      · exact h.bounded t
      · exact K.first _
      · exact tr_bound _
    _ = _ := by ring

theorem retained (h : Orbit a f) : K.speed f 0 ^ 2 ≤ 12 * K.C * c (f 0) := by
  have m := K.pos
  have q := glaeser (fun t => K.valid.nonneg (f t)) (K.ds h) (K.dds h) (K.accel_bound h)
    (by positivity)
  convert q using 1
  ring

end Collar

end ChargeLimit.Force
