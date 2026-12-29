import XuGap.Sprint01ChiralShift
import XuGap.Sprint01OrderedInsertion

/-!
# Physical Haar identities in the original real mass variable

Both inputs are integrals of the pinned ordered fields or their
pointwise derivative. In particular, no change of parameter, inverse
Pfaffian, normalized state, or derivative under an integral is required.
-/
noncomputable section
namespace XuGap.Sprint01
open MeasureTheory
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

namespace Rows

def tangentRead (x dx : Rows) := -x.field 1 + dx.field 1 + (-2)*x.Q + x.R + x.S

theorem tangentReadEq (x dx : Rows) :
    tangentRead x dx = -x.field 1 - dx.active + x.opposite + x.farPrime dx := by
  unfold tangentRead field active opposite farPrime
  ring

theorem tangentIntegral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (p dp : Ω → Rows)
    (hp : SummableRows μ p) (hd : SummableRows μ dp) :
    Integrable (fun u => tangentRead (p u) (dp u)) μ ∧
    (∫ u, tangentRead (p u) (dp u) ∂μ) = tangentRead (total μ p) (total μ dp) := by
  obtain ⟨hf, ef⟩ := fieldIntegral μ p hp 1
  obtain ⟨hg, eg⟩ := fieldIntegral μ dp hd 1
  have hn : Integrable (fun u => -(p u).field 1) μ := hf.neg
  have h₁ : Integrable (fun u => -(p u).field 1 + (dp u).field 1) μ := hf.neg.add hg
  have h₂ : Integrable (fun u => -(p u).field 1 + (dp u).field 1 + (-2)*(p u).Q) μ :=
    h₁.add (hp.q.const_mul _)
  have h₃ : Integrable (fun u => -(p u).field 1 + (dp u).field 1 + (-2)*(p u).Q + (p u).R) μ :=
    h₂.add hp.r
  refine ⟨h₃.add hp.s, ?_⟩
  unfold tangentRead
  rw [integral_add h₃ hp.s, integral_add h₂ hp.r, integral_add h₁ (hp.q.const_mul _),
    integral_add hn hg]
  simp only [Pi.neg_apply, integral_neg, integral_const_mul, ef, eg, total]

end Rows

namespace Source
variable {r : XuGap.ActualU1FiniteRegulator} (a : Source r)

def ordered (m : ℝ) (U : r.gaugeConfig) :=
  orderedInsertion U (a.kernel U) a.w a.i (a.weight U * a.force U)
    (a.weight U * (r.beta:ℂ)⁻¹) m

theorem orderedJet (U : r.gaugeConfig) :
    a.ordered 0 U = (a.point false U).field 1 ∧
    HasDerivAt (fun m => a.ordered m U)
      (Rows.tangentRead (a.point false U) (a.point true U)) 0 := by
  by_cases h : gaugeDensity r.beta U = 0
  · simp only [ordered, orderedInsertion, weight, h, Complex.ofReal_zero, zero_mul, mul_zero,
      add_zero, point, components, Rows.tangentRead, Rows.field, neg_zero, sub_zero]
    exact ⟨True.intro, hasDerivAt_const _ _⟩
  have hk := overlapKernel r.geometry.even (a.derivD U) (a.skew U h)
  have hs : (measured r.geometry.even).N a.w a.i = 0 := by
    change -charge a.w a.i = 0
    rw [a.sep, neg_zero]
  unfold point ordered
  rw [projectedPack r U h (a.index U h) false, projectedPack r U h (a.index U h) true,
    Rows.tangentReadEq]
  exact ⟨orderedAtZero r.geometry.even U _ _ a.w a.i hs hk _ _,
    orderedTangent r.geometry.even h _ _ a.w a.i hs hk _ _⟩

def orderedPrime (U : r.gaugeConfig) := deriv (fun m => a.ordered m U) 0

theorem readIdentities (hf : a.FiniteReads) :
    Integrable (a.ordered 0) (linkMeasure r.geometry.n) ∧
    Integrable a.orderedPrime (linkMeasure r.geometry.n) ∧
    (∫ U, a.ordered 0 U ∂linkMeasure r.geometry.n) = (a.read false).field 1 ∧
    (∫ U, a.orderedPrime U ∂linkMeasure r.geometry.n) =
      Rows.tangentRead (a.read false) (a.read true) := by
  have e₀ : a.ordered 0 = fun U => (a.point false U).field 1 := funext fun U => (a.orderedJet U).1
  have e₁ : a.orderedPrime = fun U => Rows.tangentRead (a.point false U) (a.point true U) :=
    funext fun U => (a.orderedJet U).2.deriv
  rw [e₀, e₁]
  obtain ⟨h, v⟩ := Rows.fieldIntegral _ _ (hf false) 1
  obtain ⟨g, w⟩ := Rows.tangentIntegral _ _ _ (hf false) (hf true)
  exact ⟨h, g, v, w⟩

/-- The two real physical Haar residuals give the exact contact equation
even away from exact force balance. -/
theorem measuredDeficit (hf : a.FiniteReads) :
    let x := a.read false
    let dx := a.read true
    dx.active - (x.opposite + (x.S - dx.S)) =
      -(∫ U, a.orderedPrime U ∂linkMeasure r.geometry.n) -
        (∫ U, a.ordered 0 U ∂linkMeasure r.geometry.n) := by
  obtain ⟨_, _, e₀, e₁⟩ := a.readIdentities hf
  dsimp only
  rw [e₀, e₁, Rows.tangentReadEq, Rows.farPrime, a.noMarkedDouble]
  ring

theorem physicalWard (hf : a.FiniteReads)
    (h₀ : (∫ U, a.ordered 0 U ∂linkMeasure r.geometry.n) = 0)
    (h₁ : (∫ U, a.orderedPrime U ∂linkMeasure r.geometry.n) = 0) :
    let x := a.read false
    let dx := a.read true
    dx.F - dx.Q + dx.R = (-2*x.Q + x.R) + (x.S - dx.S) ∧
    -dx.F + dx.Q - dx.R = (2*x.Q + (-x.R)) - (x.S - dx.S) := by
  have h := a.measuredDeficit hf
  dsimp only [Rows.active, Rows.opposite] at h ⊢
  rw [h₀, h₁, neg_zero, sub_zero] at h
  exact ⟨sub_eq_zero.mp h, by linear_combination -h⟩

end Source
end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.Rows.tangentRead
#print axioms XuGap.Sprint01.Rows.tangentReadEq
#print axioms XuGap.Sprint01.Rows.tangentIntegral
#print axioms XuGap.Sprint01.Source.ordered
#print axioms XuGap.Sprint01.Source.orderedJet
#print axioms XuGap.Sprint01.Source.orderedPrime
#print axioms XuGap.Sprint01.Source.readIdentities
#print axioms XuGap.Sprint01.Source.measuredDeficit
#print axioms XuGap.Sprint01.Source.physicalWard
