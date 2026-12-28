import XuGap.RowContinuity

/-!
# Original weighted Euler formula

The four terms are respectively the full gauge density variation,
the scalar insertion contact, the ordered row contacts and the
quadratic insertion. All carry their literal finite normalization.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable (r : ActualU1FiniteRegulator) (l : Link r.geometry.n) (a : Fin 3)
    {k : ℕ} (b : r.gaugeConfig → ℂ)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ)

def linkGaugeTerm (V : r.gaugeConfig) : ℂ :=
  linkAction l a (linkWeight r.beta) V * (b V * bareSource r B V)

def linkScalarTerm (V : r.gaugeConfig) : ℂ :=
  linkWeight r.beta V * (linkAction l a b V * bareSource r B V)

def linkSourceTerm (V : r.gaugeConfig) : ℂ :=
  linkWeight r.beta V * (b V * bareRowsTerm r l a B V)

def linkKineticTerm (V : r.gaugeConfig) : ℂ :=
  linkWeight r.beta V * (b V * bareKineticTerm r l a B V)

def linkReading (V : r.gaugeConfig) : ℂ :=
  linkWeight r.beta V * (b V * bareSource r B V)

theorem linkReading_original (V : r.gaugeConfig) :
    linkReading r b B V = b V * originalProduct r V (B V) :=
  mul_left_comm _ _ _

theorem linkReading_zero (V : r.gaugeConfig) (hz : ¬ originalActive r V) :
    linkGaugeTerm r l a b B V = 0 ∧ linkScalarTerm r l a b B V = 0 ∧
    linkSourceTerm r l a b B V = 0 ∧ linkKineticTerm r l a b B V = 0 := by
  have he : linkWeight r.beta V = 0 := Complex.ofReal_eq_zero.mpr (not_ne_iff.mp hz)
  simp only [linkGaugeTerm,linkScalarTerm,linkSourceTerm,linkKineticTerm,
    linkWeight_speed_zero l a r.beta V he,he,zero_mul,and_self]

variable {r l a b B}

theorem linkReading_split (h : LinkC1 l a b) (hb : LinkRows r l a B) (V : r.gaugeConfig) :
    linkAction l a (linkReading r b B) V =
      linkGaugeTerm r l a b B V + (linkScalarTerm r l a b B V +
        (linkSourceTerm r l a b B V + linkKineticTerm r l a b B V)) := by
  unfold linkReading linkGaugeTerm linkScalarTerm linkSourceTerm linkKineticTerm
  rw [linkAction_weighted _ (h.mul hb.word)]
  by_cases hz : linkWeight r.beta V = 0
  · simp only [hz,zero_mul,add_zero]
  have hv := linkWeight_nonzero_signBall r.beta hz
  rw [linkAction_mul h hb.word hv,hb.speed V hv,mul_add,mul_add,mul_add]

theorem linkReading_continuous (h : LinkC1 l a b) (hb : LinkRows r l a B) :
    Continuous (linkGaugeTerm r l a b B) ∧ Continuous (linkScalarTerm r l a b B) ∧
    Continuous (linkSourceTerm r l a b B) ∧ Continuous (linkKineticTerm r l a b B) := by
  refine ⟨(linkWeight_continuous_mul l a r.beta
    (fun _ hv => linkValue_continuous (h.mul hb.word) hv)).2,?_,?_,?_⟩
  · exact (linkWeight_continuous_mul l a r.beta
      (fun _ hv => (linkAction_continuous h hv).mul (linkValue_continuous hb.word hv))).1
  · exact (linkWeight_continuous_mul l a r.beta
      (fun _ hv => (linkValue_continuous h hv).mul (hb.rowsContinuous hv))).1
  · exact (linkWeight_continuous_mul l a r.beta
      (fun _ hv => (linkValue_continuous h hv).mul (hb.kineticContinuous hv))).1

end XuGap

#print axioms XuGap.linkReading_original
#print axioms XuGap.linkReading_zero
#print axioms XuGap.linkReading_split
#print axioms XuGap.linkReading_continuous
