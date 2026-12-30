import Recovered.Collar

/-! Expose the Wilson normalization, the stationary action and the remaining real gauge contribution. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}

def bulk (S : MagneticScales) := (1+S.x)*(S.n:ℝ)^4

theorem bulk_volume (x : 0 < S.x) : (S.n:ℝ)^4 ≤ bulk S :=
  le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right x.le)

theorem bulk_one (x : 0 < S.x) : 1 ≤ bulk S := by
  have h : (1:ℝ) ≤ S.n := by exact_mod_cast S.hn
  exact (one_le_pow₀ h (n:=4)).trans (bulk_volume x)

def priceConstant (s : Selection) (d : Caps) (B : ℝ) :=
  6*|Real.log capPrice| + (3*B+d.scalar)*radius s ^ 2 + B

structure Law (s : Selection) (S : MagneticScales) (d : Caps) where
  β : ℝ
  rest : Config S.n → ℝ
  B : ℝ
  positive : 0 ≤ β
  cost : β ≤ B*bulk S
  bound : priceConstant s d B ≤ S.C

def Law.logValue (g : Law p.s S d) (z : Table d S.n a) (U : Config S.n) :=
  gaugeLog S.n g.β U + g.rest U - (z.action.action U).re

theorem multiplicative (g : Law p.s S d) (z : Table d S.n a) (h : goodChords U (radius p.s)) :
    (Real.exp (g.logValue z U):ℂ) =
      ((twistedGauge g.β U / (Real.exp g.β)^(6*S.n^4) * Real.exp (g.rest U) : ℝ):ℂ)
        * Complex.exp (-z.action.action U) := by
  rw [Law.logValue,sub_eq_add_neg,Real.exp_add,Real.exp_add,
    gauge_value (protected_gauge g.positive h).1,Complex.ofReal_mul,
    (scalar_positive z.conjugate U).1]

theorem cost_arithmetic {L K x w y C : ℝ}
    (v : 0 ≤ B) (p : 1 ≤ B) (q : K ≤ B) (n : 0 ≤ K)
    (b : β ≤ G*B) (hs : 0 ≤ x) (m : 0 ≤ y)
    (paid : 6*|L|+(3*G+y)*x + G ≤ C)
    (g : 6*K*L - 3*β*x ≤ w) :
    -C*B ≤ w + -G*B - y*x := by
  have t : -B*|L| ≤ K*L := by
    have i := mul_le_mul_of_nonneg_left (neg_abs_le L) n
    linarith only [i,mul_le_mul_of_nonneg_right q (abs_nonneg L)]
  linarith only [mul_le_mul_of_nonneg_right paid v,g,t,mul_le_mul_of_nonneg_right b hs,
    mul_le_mul_of_nonneg_left p (mul_nonneg m hs)]

#print axioms XuGap.MagneticGrid.Recovered.bulk
#print axioms XuGap.MagneticGrid.Recovered.bulk_volume
#print axioms XuGap.MagneticGrid.Recovered.bulk_one
#print axioms XuGap.MagneticGrid.Recovered.priceConstant
#print axioms XuGap.MagneticGrid.Recovered.Law
#print axioms XuGap.MagneticGrid.Recovered.Law.logValue
#print axioms XuGap.MagneticGrid.Recovered.multiplicative
#print axioms XuGap.MagneticGrid.Recovered.cost_arithmetic

end XuGap.MagneticGrid.Recovered
end
