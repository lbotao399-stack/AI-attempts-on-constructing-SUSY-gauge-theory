import XuGap.WardLinks
import XuGap.WardTestRight

/-!
# All four terms in the variation of the measured odd contact
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sources

variable {r : XuGap.ActualU1FiniteRegulator} {I : Type} (s : Sources r I)
    (R : LinkRotation r.geometry.n) (g : SourceRow r) (i : I)

def hitDot (U : r.gaugeConfig) : ℂ :=
  chargePair charge (rowDot R g U ᵥ* overlap U + g U ᵥ* diracTangent R U) (s.f U i) +
    chargePair charge (dxRow r g U) (rowDot R (fun V => s.f V i) U) +
    (chargePair charge (rowDot R g U) (s.v U i) +
      chargePair charge (g U) (rowDot R (fun V => s.v V i) U))

variable {R g}

theorem hit_along (hf : TestPath R (fun V => s.f V i))
    (hv : TestPath R (fun V => s.v V i)) (hg : TestPath R g)
    (U : r.gaugeConfig) (hu : WilsonOpen U) :
    Along R.flow (s.hit g i) U :=
  (regular_charge charge (hg.dirac U hu) (hf U hu)).plus
    (regular_charge charge (hg U hu) (hv U hu))

theorem hit_derivative (hf : TestPath R (fun V => s.f V i))
    (hv : TestPath R (fun V => s.v V i)) (hg : TestPath R g)
    (U : r.gaugeConfig) (hu : WilsonOpen U) :
    HasDerivAt (fun t => s.hit g i (R.flow.move t U)) (s.hitDot R g i U) 0 := by
  have hd := (regular_charge charge (hg.dirac U hu) (hf U hu)).at_zero
  have he := (regular_charge charge (hg U hu) (hv U hu)).at_zero
  rw [charge_product U hg.dirac hf hu,hg.dirac_dot U hu] at hd
  rw [charge_product U hg hv hu] at he
  exact hd.add he

theorem phase_along (hf : ∀ k, TestPath R (fun V => s.f V k))
    (hv : ∀ k, TestPath R (fun V => s.v V k)) (hg : TestPath R g)
    (l : List I) (p : Fin l.length) (U : r.gaugeConfig) (hu : WilsonOpen U) :
    Along R.flow (s.phase g l p) U :=
  (along_const ((-1:ℂ)^p.val)).times
    (s.hit_along (l.get p) (hf _) (hv _) hg U hu)

theorem phase_derivative (hf : ∀ k, TestPath R (fun V => s.f V k))
    (hv : ∀ k, TestPath R (fun V => s.v V k)) (hg : TestPath R g)
    (l : List I) (p : Fin l.length) (U : r.gaugeConfig) (hu : WilsonOpen U) :
    velocity R.flow (s.phase g l p) U =
      (-1:ℂ)^p.val * s.hitDot R g (l.get p) U :=
  ((s.hit_derivative (l.get p) (hf _) (hv _) hg U hu).const_mul ((-1:ℂ)^p.val)).deriv

#print axioms XuGap.Measured.Sources.hitDot
#print axioms XuGap.Measured.Sources.hit_along
#print axioms XuGap.Measured.Sources.hit_derivative
#print axioms XuGap.Measured.Sources.phase_along
#print axioms XuGap.Measured.Sources.phase_derivative

end XuGap.Measured.Sources
