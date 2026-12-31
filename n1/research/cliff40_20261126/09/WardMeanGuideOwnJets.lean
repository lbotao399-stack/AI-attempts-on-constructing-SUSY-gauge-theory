import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace WardMeanGuideOwnJets

/-- Exact derivative word subtraction: every term retains a small
matrix deviation and the increment A. -/
theorem tangent_word_split {R : Type*} [Ring R] (L A R' : R) :
    L*A*R'-A=(L-1)*A*R'+A*(R'-1) := by noncomm_ring

/-- For curvature's inverse term the same exact two-small-factor
decomposition holds before differentiating the moving coarse parameter. -/
theorem inverse_curvature_split {R : Type*} [Ring R] (P dP S : R) :
    P*dP*P-S=(dP-S)+(P-1)*dP*P+dP*(P-1) := by noncomm_ring

/-- Exact derivative of a moving connector, in ordered noncommuting
matrix products. K is curvature and D its own fine tangent. -/
theorem connector_derivative {R : Type*} [Ring R]
    (W I Wdot K D : R) (h : I*W=1) :
    Wdot*K*I+W*D*I-W*K*I*Wdot*I =
      W*D*I + ((Wdot*I)*(W*K*I)-(W*K*I)*(Wdot*I)) := by
  have h' : Wdot*I*(W*K*I)=Wdot*K*I := by
    rw [← mul_assoc (Wdot*I) (W*K) I, ← mul_assoc (Wdot*I) W K,
      mul_assoc Wdot I W,h,mul_one]
  rw [h']
  noncomm_ring

/-- Exact direct-row subtraction (message/sqrt(d) supplied as a
separate coefficient); the commutator must remain. -/
theorem clover_message_split {R : Type*} [Ring R]
    (W I K L C Visual Msg Comm : R) (hm : K+C-Visual=Msg) :
    W*(K+L)*I+Comm-W*Visual*I =
       W*(Msg+(L-C))*I+Comm := by
  rw [← hm]
  noncomm_ring

/-- Coarse normalized derivative rates: two small factors before /g. -/
theorem physical_rate (a b c : ℚ) (ha:a=-(1/2)) (hb:b=-(1/2)) (hc:c=1/2) :
    a+b+c=-(1/2) := by linarith

/-- A positive direct threshold has unequal one-sided derivative
coefficients whenever both curvature and chord slope are nonzero. -/
theorem clipping_kink (t k v d : ℝ) (ht:0<t) (hk:0<k) (hv:0<v) :
    d - k*v/t < d := by
  exact sub_lt_self _ (div_pos (mul_pos hk hv) ht)

theorem read_collar (B d : ℕ) (hB:100≤B) (hd:d≤2) :
    24*B+1≤32*B ∧ d+25*B≤26*B ∧ d+30*B<32*B := by omega

#print axioms tangent_word_split
#print axioms inverse_curvature_split
#print axioms connector_derivative
#print axioms clover_message_split
#print axioms physical_rate
#print axioms clipping_kink
#print axioms read_collar
end WardMeanGuideOwnJets
