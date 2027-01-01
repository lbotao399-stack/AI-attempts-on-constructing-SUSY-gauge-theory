import Su2Thermal.Base

/-! The three spatial periods coincide. The time period is independent.
The charge and spin matrices, order of product coordinates, Haar
probability and plaquette weight are shared with the original box. -/

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean at 7b56eecdf. -/
section
namespace Thermal.ActualFiniteSU2OverlapU01
noncomputable section
open scoped Matrix BigOperators
open MeasureTheory Complex

abbrev Site (n : Shape) := Fin n.space × Fin n.space × Fin n.space × Fin n.time

abbrev Link (n : Shape) := Site n × Fin 4

abbrev Config (n : Shape) := Link n → SU2

abbrev Slot (n : Shape) := Site n × Fin 4 × Fin 3

abbrev Op (n : Shape) := Matrix (Slot n) (Slot n) ℂ

structure Geometry where
  n : Shape
  lower : 2 ≤ n.space
  even : Even n.space
  time_lower : 2 ≤ n.time
  time_even : Even n.time

def coord {n : Shape} (x : Site n) (μ : Fin 4) : Fin (axis n μ) :=
  match μ with
  | ⟨0, _⟩ => x.1
  | ⟨1, _⟩ => x.2.1
  | ⟨2, _⟩ => x.2.2.1
  | ⟨3, _⟩ => x.2.2.2

def advance {n : Shape} (x : Site n) (μ : Fin 4) : Site n :=
  (if μ=0 then x.1+1 else x.1,
   if μ=1 then x.2.1+1 else x.2.1,
   if μ=2 then x.2.2.1+1 else x.2.2.1,
   if μ=3 then x.2.2.2+1 else x.2.2.2)

def spinSeam {n : Shape} (x : Site n) (μ : Fin 4) : ℂ :=
  if (coord x μ).val + 1 = axis n μ then -1 else 1

def plaquette {n : Shape} (U : Config n) (x : Site n) (μ ν : Fin 4) : Mat2 :=
  fundamental (U (x,μ)) * fundamental (U (advance x μ,ν)) *
    star (fundamental (U (advance x ν,μ))) * star (fundamental (U (x,ν)))

def gaugeDensity {n : Shape} (β : ℝ) (U : Config n) : ℝ :=
  ∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
    if μ<ν then plaquetteWeight β (plaquette U x μ ν) else 1

def linkMeasure (n : Shape) : Measure (Config n) :=
  Measure.pi (fun _ : Link n => gaugeHaar)

def liftSpin {n : Shape} (M : Matrix (Fin 4) (Fin 4) ℂ) : Op n :=
  fun i j => if i.1=j.1 ∧ i.2.2=j.2.2 then M i.2.1 j.2.1 else 0

def chir {n : Shape} : Op n := liftSpin gradingSpin

def charge {n : Shape} : Op n := liftSpin chargeSpin

def shift {n : Shape} (U : Config n) (μ : Fin 4) : Op n :=
  fun i j => if j.1 = advance i.1 μ ∧ i.2.1=j.2.1 then
    spinSeam i.1 μ * (adjColor (U (i.1,μ)) i.2.2 j.2.2 : ℂ) else 0

def wilsonLap {n : Shape} (U : Config n) (μ : Fin 4) : Op n :=
  1 - (1/2:ℂ) • (shift U μ + star (shift U μ))

def wilsonDiff {n : Shape} (U : Config n) (μ : Fin 4) : Op n :=
  (1/2:ℂ) • (shift U μ - star (shift U μ))

def wilsonX {n : Shape} (U : Config n) : Op n :=
  -1 + ∑ μ : Fin 4, (wilsonLap U μ + liftSpin (gammaSpin μ) * wilsonDiff U μ)

def wilsonH {n : Shape} (U : Config n) : Op n := chir * wilsonX U

def slack {n : Shape} (H : Op n) : Op n := 1 - (1/256:ℂ) • H^2

def polarity {n : Shape} (H : Op n) : Op n :=
  ((1/16:ℂ) • H) * ∑' k : ℕ, (signCoeff k : ℂ) • (slack H)^k

def overlap {n : Shape} (U : Config n) : Op n :=
  (1/2:ℂ) • (1 + chir * polarity (wilsonH U))

def massive {n : Shape} (U : Config n) (m : ℝ) : Op n :=
  (m:ℂ) • 1 + ((1-m:ℝ):ℂ) • overlap U

def majoranaMatrix {n : Shape} (U : Config n) (m : ℝ) : Op n :=
  charge * massive U m

theorem massive_zero {n : Shape} (U : Config n) :
    massive U masslessTuning = overlap U := by
  simp [massive,masslessTuning]

def siteOrder (n : Shape) : Site n ≃ Fin (n.space*(n.space*(n.space*n.time))) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
    finProdFinEquiv)).trans finProdFinEquiv

def slotCount (n : Shape) : ℕ := n.space*(n.space*(n.space*n.time))*(4*3)

def slotOrder (n : Shape) : Slot n ≃ Fin (slotCount n) :=
  (Equiv.prodCongr (siteOrder n) finProdFinEquiv).trans finProdFinEquiv

def orderedMatrix {n : Shape} (A : Op n) : Matrix (Fin (slotCount n)) (Fin (slotCount n)) ℂ :=
  fun i j => A ((slotOrder n).symm i) ((slotOrder n).symm j)

theorem slotCount_eq (n : Shape) : slotCount n = 12*(n.space^3*n.time) := by
  unfold slotCount
  ring

def fieldWord {n : Shape} (U : Config n) (m : ℝ) (k : ℕ)
    (f : Fin k → Slot n → ℂ) : ℂ :=
  orderedWord (slotCount n) k (orderedMatrix (majoranaMatrix U m))
    (fun j i => f j ((slotOrder n).symm i))

def vacuum {n : Shape} (U : Config n) (m : ℝ) : ℂ :=
  pfaffianOrdered (slotCount n) (orderedMatrix (majoranaMatrix U m))

theorem fieldWord_empty {n : Shape} (U : Config n) (m : ℝ) :
    fieldWord U m 0 (fun j => Fin.elim0 j) = vacuum U m := by
  unfold fieldWord vacuum pfaffianOrdered
  congr
  funext j
  exact Fin.elim0 j

def smearedGluinoRow {n : Shape} (a : ℝ) (f : Slot n → ℂ) : Slot n → ℂ :=
  fun i => ((a^2 * Real.sqrt a : ℝ):ℂ) * f i

def equationRow {n : Shape} (a m : ℝ) (U : Config n)
    (f : Slot n → ℂ) : Slot n → ℂ :=
  fun i => ((a * Real.sqrt a : ℝ):ℂ) * ∑ j : Slot n, f j * massive U m j i

def denominator {n : Shape} (β m : ℝ) : ℂ :=
  ∫ U : Config n, (gaugeDensity β U : ℂ) * vacuum U m ∂linkMeasure n

def numerator {n : Shape} (β m : ℝ) (k : ℕ)
    (f : Config n → Fin k → Slot n → ℂ) : ℂ :=
  ∫ U : Config n, (gaugeDensity β U : ℂ) * fieldWord U m k (f U) ∂linkMeasure n

def expectation {n : Shape} (β m : ℝ) (k : ℕ)
    (f : Config n → Fin k → Slot n → ℂ) : ℂ :=
  numerator β m k f / denominator (n:=n) β m

theorem numerator_empty {n : Shape} (β m : ℝ) :
    numerator (n:=n) β m 0 (fun _ j => Fin.elim0 j) =
      denominator (n:=n) β m := by
  simp [numerator,denominator,fieldWord_empty]

theorem expectation_empty {n : Shape} (β m : ℝ)
    (h : denominator (n:=n) β m ≠ 0) :
    expectation (n:=n) β m 0 (fun _ j => Fin.elim0 j)=1 := by
  rw [expectation,numerator_empty,div_self h]

structure FixedRegulator where
  geometry : Geometry
  spacing : ℝ
  spacing_pos : 0<spacing
  beta : ℝ
  beta_nonneg : 0≤beta

abbrev FixedRegulator.gaugeConfig (r : FixedRegulator) := Config r.geometry.n

abbrev FixedRegulator.slots (r : FixedRegulator) := Slot r.geometry.n

def FixedRegulator.originalDenominator (r : FixedRegulator) : ℂ :=
  denominator (n:=r.geometry.n) r.beta masslessTuning

def FixedRegulator.physicalFieldRow (r : FixedRegulator) (f : r.slots → ℂ) :
    r.slots → ℂ := smearedGluinoRow r.spacing f

end
end Thermal.ActualFiniteSU2OverlapU01
end

/-! Rectangular adaptation of n1/research/mass_gap_u01_finite_input_20261228/ActualMicroscopicRowsU01.lean at 7b56eecdf. -/
section
namespace Thermal.ActualMicroscopicRowsU01
noncomputable section
open scoped Matrix BigOperators
open Thermal.ActualFiniteSU2OverlapU01

def retreat {n : Shape} (x : Site n) (μ : Fin 4) : Site n :=
  (if μ=0 then x.1-1 else x.1,
   if μ=1 then x.2.1-1 else x.2.1,
   if μ=2 then x.2.2.1-1 else x.2.2.1,
   if μ=3 then x.2.2.2-1 else x.2.2.2)

def move {n : Shape} (x : Site n) (s : Step) : Site n :=
  if s.2 then advance x s.1 else retreat x s.1

theorem retreat_advance {n : Shape} (x : Site n) (μ : Fin 4) :
    retreat (advance x μ) μ=x := by
  fin_cases μ <;> simp [advance,retreat]

theorem advance_comm {n : Shape} (x : Site n) (μ ν : Fin 4) :
    advance (advance x μ) ν=advance (advance x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> simp [advance]

end
end Thermal.ActualMicroscopicRowsU01
end

/-! Rectangular adaptation of n1/research/mass_gap_u01_finite_input_20261228/ActualU1FiniteInput.lean at 7b56eecdf. -/
section
namespace Thermal
noncomputable section
open MeasureTheory
open ActualFiniteSU2OverlapU01

abbrev ActualU1FiniteRegulator := FixedRegulator

structure ActualU1FiniteSourceRequest (r : ActualU1FiniteRegulator) where
  degree : ℕ
  rows : r.gaugeConfig → Fin degree → r.slots → ℂ

end
end Thermal
end
