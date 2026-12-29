import XuGap.Sprint01TraceRow
import XuGap.Sprint01Regression

/-!
# The six actual scalar traces of a finite separated packet

Arbitrary fixed finite sums allow spin and color components, all four
signed current displacements and clover products in the coefficients.
The reading is explicitly the real part, as used in the ratio checker.
-/
noncomputable section
namespace XuGap.Sprint01
open Finset ActualU03WardMass948 XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure

variable {r : XuGap.ActualU1FiniteRegulator} {s : ℤ} {L : Type} [Fintype L]

def realTrace (p : L → TraceRow r s) (T : SpinMatrix) (m : ℝ) : ℝ :=
  (∑ l, (p l).value T m).re

def realMark (p : L → TraceRow r s) (T : SpinMatrix) : ℝ := (∑ l, (p l).mark T).re

theorem traceDerivative (p : L → TraceRow r s) (T : SpinMatrix)
    (hν : ∀ U : r.gaugeConfig, gaugeDensity r.beta U ≠ 0 → (4:ℤ) ∣ indexValue r U) :
    HasDerivAt (realTrace p T) (realMark p T) 0 := by
  have hd : HasDerivAt (fun m => ∑ l, (p l).value T m) (∑ l, (p l).mark T) 0 :=
    HasDerivAt.sum fun l _ => (p l).derivative hν T
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd

theorem traceZero (p : L → TraceRow r s) {T : SpinMatrix} (ht : Shape s T)
    (sign : s = 1 ∨ s = -1)
    (hν : ∀ U : r.gaugeConfig, gaugeDensity r.beta U ≠ 0 → (4:ℤ) ∣ indexValue r U) :
    realTrace p T 0 = 0 := by
  simp only [realTrace, fun l => (p l).vanishing hν ht sign, sum_const_zero, Complex.zero_re]

structure TracePacket (r : XuGap.ActualU1FiniteRegulator) (A B C : Type) where
  chi : A → TraceRow r 1
  super : B → TraceRow r (-1)
  tensor : C → TraceRow r (-1)

namespace TracePacket
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (p : TracePacket r A B C)

def second := chargeSpin * gammaSpin 3

def ratio (m : ℝ) : ℝ :=
  wardMass (realTrace p.chi chargeSpin m) (realTrace p.chi second m)
    (realTrace p.super chargeSpin m) (realTrace p.super second m)
    (realTrace p.tensor chargeSpin m) (realTrace p.tensor second m)

def c := realTrace p.chi second 0
def t := realTrace p.tensor chargeSpin 0
def s₀ := realTrace p.super chargeSpin 0
def ds := realMark p.super second
def dt := realMark p.tensor second

variable (hν : ∀ U : r.gaugeConfig, gaugeDensity r.beta U ≠ 0 → (4:ℤ) ∣ indexValue r U)
include hν

theorem threeZeros :
    realTrace p.chi chargeSpin 0 = 0 ∧ realTrace p.super second 0 = 0 ∧
      realTrace p.tensor second 0 = 0 :=
  ⟨traceZero p.chi shapeCharge (.inl rfl) hν, traceZero p.super shapeSecond (.inr rfl) hν,
   traceZero p.tensor shapeSecond (.inr rfl) hν⟩

theorem slope (hc : p.c ≠ 0) (ht : p.t ≠ 0) :
    p.ratio 0 = 0 ∧ HasDerivAt p.ratio (ratioSlope p.c p.t p.s₀ p.ds p.dt) 0 := by
  obtain ⟨a,b,c⟩ := p.threeZeros hν
  refine ⟨?_, ?_⟩
  · simpa only [inv_one, one_mul, ratio, TracePacket.c, s₀, t] using
      (mass_zero _ p.c p.s₀ _ p.t _ 1 a b c hc ht zero_lt_one).2
  exact ratioDerivative (traceDerivative p.chi chargeSpin hν) (traceDerivative p.chi second hν)
    (traceDerivative p.super chargeSpin hν) (traceDerivative p.super second hν)
    (traceDerivative p.tensor chargeSpin hν) (traceDerivative p.tensor second hν) a b c hc ht

variable {I J V K : Type} [Fintype I] [Fintype J] [Fintype K] [AddCommGroup V] [Module ℂ V]

theorem shiftedMass (q : K → Fitted r I J V) (hc : p.c ≠ 0) (ht : p.t ≠ 0)
    (hu : ∀ j, (q j).branch.u₁ ≠ 0)
    (χ : ∑ j, (q j).branch.c = (p.c:ℂ))
    (S : ∑ j, (q j).branch.ds = (p.ds:ℂ))
    (T : ∑ j, (q j).branch.dt = (p.dt:ℂ)) :
    ((deriv p.ratio 0 - 2:ℝ):ℂ) =
      -(∑ j, (q j).remainder ((-p.s₀/p.t:ℝ):ℂ))/(p.c:ℂ) := by
  rw [(p.slope hν hc ht).2.deriv]
  exact combinedSlope (fun j => (q j).branch)
    (fun j => (q j).remainder ((-p.s₀/p.t:ℝ):ℂ))
    p.c p.t p.s₀ p.ds p.dt hc ht χ S T
    (fun j => (q j).shiftedReading _ (hu j))

end TracePacket
end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.realTrace
#print axioms XuGap.Sprint01.realMark
#print axioms XuGap.Sprint01.traceDerivative
#print axioms XuGap.Sprint01.traceZero
#print axioms XuGap.Sprint01.TracePacket
#print axioms XuGap.Sprint01.TracePacket.second
#print axioms XuGap.Sprint01.TracePacket.ratio
#print axioms XuGap.Sprint01.TracePacket.c
#print axioms XuGap.Sprint01.TracePacket.t
#print axioms XuGap.Sprint01.TracePacket.s₀
#print axioms XuGap.Sprint01.TracePacket.ds
#print axioms XuGap.Sprint01.TracePacket.dt
#print axioms XuGap.Sprint01.TracePacket.threeZeros
#print axioms XuGap.Sprint01.TracePacket.slope
#print axioms XuGap.Sprint01.TracePacket.shiftedMass
