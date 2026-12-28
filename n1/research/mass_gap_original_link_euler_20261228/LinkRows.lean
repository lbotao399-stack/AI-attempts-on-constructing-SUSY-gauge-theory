import XuGap.RegularWord
import XuGap.MovingClover
import XuGap.LinkIntegration
import XuGap.SourceTangent

/-!
# The unintegrated action on a general moving row word

Every row is differentiated in place. The two slots from the
kinetic term are appended in the original order with coefficient 1/2.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {r : ActualU1FiniteRegulator} {l : Link r.geometry.n} {a : Fin 3} {k : ℕ}
    {B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ}

def LinkRows (r : ActualU1FiniteRegulator) (l : Link r.geometry.n) (a : Fin 3)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) : Prop :=
  ∀ i j, LinkC1 l a (fun V => B V i j)

def linkRowsSpeed (r : ActualU1FiniteRegulator) (l : Link r.geometry.n) (a : Fin 3)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) (V : r.gaugeConfig) :
    Matrix (Fin k) r.slots ℂ :=
  Matrix.of fun i j => linkAction l a (fun U => B U i j) V

def bareSource (r : ActualU1FiniteRegulator)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) (V : r.gaugeConfig) :=
  fieldWord V masslessTuning k (B V)

def bareRowsTerm (r : ActualU1FiniteRegulator) (l : Link r.geometry.n) (a : Fin 3)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) (V : r.gaugeConfig) : ℂ :=
  ∑ i, fieldWord V masslessTuning k ((B V).updateRow i (linkRowsSpeed r l a B V i))

def bareKineticTerm (r : ActualU1FiniteRegulator) (l : Link r.geometry.n) (a : Fin 3)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) (V : r.gaugeConfig) : ℂ :=
  (1/2 : ℂ) * slotPair (slotOrder r.geometry.n) (actualU1Form r V) (B V)
    (linkAction l a (actualU1Form r) V)

theorem linkRows_const (r : ActualU1FiniteRegulator) (l : Link r.geometry.n) (a : Fin 3)
    (C : Matrix (Fin k) r.slots ℂ) : LinkRows r l a (fun _ => C) :=
  fun _ _ => linkC1_const _ _ _

theorem LinkRows.word (hb : LinkRows r l a B) : LinkC1 l a (bareSource r B) := by
  intro p hw
  exact pathC1_slotWord (slotOrder r.geometry.n) (slotCount_pos _)
    (A := fun z => actualU1Form r (oneLinkPath l a z))
    (R := fun z => B (oneLinkPath l a z))
    (fun i j => ((oneLink_regular l a).form hw masslessTuning).entry i j)
    (fun i j => hb i j p hw)

theorem linkForm_C1 (r : ActualU1FiniteRegulator) (l : Link r.geometry.n) (a : Fin 3) :
    LinkC1 l a (actualU1Form r) :=
  fun _ hw => (oneLink_regular l a).form hw masslessTuning

theorem LinkRows.speed (hb : LinkRows r l a B) (V : r.gaugeConfig) (hv : signBall V) :
    linkAction l a (bareSource r B) V =
      bareRowsTerm r l a B V + bareKineticTerm r l a B V := by
  have hp : signBall (oneLinkPath l a (0,V)) := by rwa [oneLink_zero]
  have hf := linkForm_C1 r l a (0,V) hp
  have he (i j : r.slots) :
      HasDerivAt (fun t => actualU1Form r (oneLinkPath l a (t,V)) i j)
        (linkAction l a (actualU1Form r) V i j) 0 := by
    have hi := (hf.entry i j).at_point
    rw [pathSpeed_entry hf] at hi
    exact hi
  have hd := (moving_slot (slotOrder r.geometry.n) (slotCount_pos _)
    (A := fun t => actualU1Form r (oneLinkPath l a (t,V)))
    (B := fun t => B (oneLinkPath l a (t,V))) (D := linkAction l a (actualU1Form r) V)
    (V := linkRowsSpeed r l a B V) he (fun i j => (hb i j _ hp).at_point)).deriv
  rw [oneLink_zero] at hd
  exact hd

end XuGap

#print axioms XuGap.linkRows_const
#print axioms XuGap.LinkRows.word
#print axioms XuGap.linkForm_C1
#print axioms XuGap.LinkRows.speed
