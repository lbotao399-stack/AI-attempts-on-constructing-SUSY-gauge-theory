import XuGap.Sprint01HaarJet

/-!
# From physical contact insertions to the selected marked row

One fixed color, link direction, external slot and active spin coordinate.
The coefficient can include the separated clover, spin and test weights.
The same carrier and collar weight occur in both terms of the first jet.
-/
noncomputable section
namespace XuGap.Sprint01
open MeasureTheory Filter Topology
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

structure Source (r : XuGap.ActualU1FiniteRegulator) where
  w : r.slots
  i : r.slots
  coeff : r.gaugeConfig → ℂ
  force : r.gaugeConfig → ℂ
  derivD : r.gaugeConfig → Op r.geometry.n
  sep : charge w i = 0
  skew : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ j k,
    (charge (n := r.geometry.n) * derivD U : Op r.geometry.n) j k =
      -(charge (n := r.geometry.n) * derivD U : Op r.geometry.n) k j
  index : ∀ U, gaugeDensity r.beta U ≠ 0 → (4:ℤ) ∣ indexValue r U

namespace Source
variable {r : XuGap.ActualU1FiniteRegulator} (a : Source r)

def weight (U : r.gaugeConfig) := (gaugeDensity r.beta U : ℂ) * a.coeff U
def kernel (U : r.gaugeConfig) (j k : r.slots) : ℂ :=
  (charge (n := r.geometry.n) * a.derivD U : Op r.geometry.n) j k

def point (marked : Bool) (U : r.gaugeConfig) :=
  components r (selected r U marked) (a.kernel U) (fun j k => a.derivD U j k)
    a.w a.i (a.weight U * a.force U) (a.weight U * (r.beta : ℂ)⁻¹)

def physicalAt (t : ℂ) (ht : t ≠ 0) (b : Bool) (U : r.gaugeConfig) :=
  physical (measured r.geometry.even) t ht (sourceKet r U b) (a.kernel U)
    a.w a.i (a.weight U * a.force U) (a.weight U * (r.beta : ℂ)⁻¹)

theorem reduceAt (t : ℂ) (ht : t ≠ 0) (b : Bool) (U : r.gaugeConfig) :
    a.physicalAt t ht b U = t^2 * (a.point b U).field (t^2) := by
  by_cases hu : gaugeDensity r.beta U = 0
  · simp [physicalAt, physical, point, components, Rows.field, weight, hu]
  have hsep : (measured r.geometry.even).N a.w a.i = 0 := by
    change -charge a.w a.i = 0
    rw [a.sep, neg_zero]
  unfold point physicalAt
  rw [projectedPack r U hu (a.index U hu) b]
  exact factor _ (overlapKernel r.geometry.even (a.derivD U) (a.skew U hu))
    t ht _ a.w a.i hsep _ _

def read (b : Bool) : Rows := Rows.total (linkMeasure r.geometry.n) (a.point b)

theorem noMarkedDouble : (a.read true).D = 0 := by
  have hz (U : r.gaugeConfig) : (a.point true U).D = 0 := by
    simp [point, components, selected, degree]
  simp only [read, Rows.total, hz, integral_zero]

def integralJet (t : ℂ) : ℂ :=
  if ht : t ≠ 0 then
    ∫ U, (a.physicalAt t ht false U + (1-t^2) * a.physicalAt t ht true U)
      ∂linkMeasure r.geometry.n
  else 0

def FiniteReads : Prop :=
  ∀ b, Rows.SummableRows (linkMeasure r.geometry.n) (a.point b)

theorem integralFormula (hf : a.FiniteReads) (t : ℂ) (ht : t ≠ 0) :
    a.integralJet t = Rows.insertion (a.read false) (a.read true) t := by
  rw [integralJet, dif_pos ht]
  simp_rw [reduceAt]
  obtain ⟨h₀, eq₀⟩ := Rows.fieldIntegral _ _ (hf false) (t^2)
  obtain ⟨h₁, eq₁⟩ := Rows.fieldIntegral _ _ (hf true) (t^2)
  rw [integral_add (h₀.const_mul _) ((h₁.const_mul _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, eq₀, eq₁]
  rfl

/-- Only the physical zeroth and first Haar identities are used. In
particular the single-contact derivative includes its explicit leg term. -/
theorem selectedWard (hf : a.FiniteReads) (h₀ : a.integralJet 1 = 0)
    (h₁ : HasDerivAt a.integralJet 0 1) :
    let x := a.read false
    let dx := a.read true
    dx.F - dx.Q + dx.R = (-2*x.Q + x.R) + (x.S - dx.S) ∧
    -dx.F + dx.Q - dx.R = (2*x.Q + (-x.R)) - (x.S - dx.S) := by
  have he : Rows.insertion (a.read false) (a.read true) =ᶠ[𝓝 1] a.integralJet := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with t ht
    exact (a.integralFormula hf t ht).symm
  rw [a.integralFormula hf 1 one_ne_zero] at h₀
  have h := Rows.jetBalance _ _ h₀ (h₁.congr_of_eventuallyEq he)
  rw [Rows.farPrime, a.noMarkedDouble, sub_zero, Rows.opposite, Rows.active] at h
  dsimp only
  exact ⟨h, by linear_combination -h⟩

end Source
end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.Source
#print axioms XuGap.Sprint01.Source.weight
#print axioms XuGap.Sprint01.Source.kernel
#print axioms XuGap.Sprint01.Source.point
#print axioms XuGap.Sprint01.Source.physicalAt
#print axioms XuGap.Sprint01.Source.reduceAt
#print axioms XuGap.Sprint01.Source.read
#print axioms XuGap.Sprint01.Source.noMarkedDouble
#print axioms XuGap.Sprint01.Source.integralJet
#print axioms XuGap.Sprint01.Source.FiniteReads
#print axioms XuGap.Sprint01.Source.integralFormula
#print axioms XuGap.Sprint01.Source.selectedWard
