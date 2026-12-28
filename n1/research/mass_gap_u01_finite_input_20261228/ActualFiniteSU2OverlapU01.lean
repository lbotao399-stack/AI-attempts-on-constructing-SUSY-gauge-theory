import XuGap.ActualSU2HaarU01
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Literal finite-regulator definitions for Xu U01 (no U02 positivity assertion).
Source: original donor Cliff/Gap/Series at 986dd35..., gauge_weight.md,
measure_and_chiral.md, occupied_words and the all-four-AP common trajectory.
-/
namespace XuGap.ActualFiniteSU2OverlapU01
noncomputable section
open scoped Matrix BigOperators
open MeasureTheory Complex
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev SU2 := XuGap.ActualSU2HaarU01.SU2
abbrev Site (n : ℕ) := Fin n × Fin n × Fin n × Fin n
abbrev Link (n : ℕ) := Site n × Fin 4
abbrev Config (n : ℕ) := Link n → SU2
abbrev Slot (n : ℕ) := Site n × Fin 4 × Fin 3
abbrev Op (n : ℕ) := Matrix (Slot n) (Slot n) ℂ

structure Geometry where
  n : ℕ
  lower : 2 ≤ n
  even : Even n

def coord {n : ℕ} (x : Site n) (μ : Fin 4) : Fin n :=
  ![x.1,x.2.1,x.2.2.1,x.2.2.2] μ

def advance {n : ℕ} [NeZero n] (x : Site n) (μ : Fin 4) : Site n :=
  (if μ=0 then x.1+1 else x.1,
   if μ=1 then x.2.1+1 else x.2.1,
   if μ=2 then x.2.2.1+1 else x.2.2.1,
   if μ=3 then x.2.2.2+1 else x.2.2.2)

def spinSeam {n : ℕ} (x : Site n) (μ : Fin 4) : ℂ :=
  if (coord x μ).val + 1 = n then -1 else 1

def fundamental (u : SU2) : Mat2 := XuGap.ActualSU2HaarU01.mat u
def traceReal (u : Mat2) : ℝ := (Matrix.trace u).re

def plaquette {n : ℕ} [NeZero n] (U : Config n) (x : Site n) (μ ν : Fin 4) : Mat2 :=
  fundamental (U (x,μ)) * fundamental (U (advance x μ,ν)) *
    star (fundamental (U (advance x ν,μ))) * star (fundamental (U (x,ν)))

-- The actual unnormalized smooth collar, not a Wilson-only gauge law.
def cutoffBump (u : Mat2) : ℝ :=
  if (240:ℝ)^2 * (2-traceReal u) < 1 then
    Real.exp (-(1-(240:ℝ)^2*(2-traceReal u))⁻¹) else 0

-- The unique canonical normalized Haar on the actual compact SU(2) group.
abbrev gaugeHaar : Measure SU2 := XuGap.ActualSU2HaarU01.haar
def collar (u : Mat2) : ℝ :=
  ∫ v : SU2, cutoffBump (fundamental v) * cutoffBump (star u * fundamental v) ∂gaugeHaar

def plaquetteWeight (β : ℝ) (u : Mat2) : ℝ :=
  Real.exp ((β/2)*traceReal u) * collar u

def gaugeDensity {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) : ℝ :=
  ∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
    if μ<ν then plaquetteWeight β (plaquette U x μ ν) else 1

def linkMeasure (n : ℕ) : Measure (Config n) :=
  Measure.pi (fun _ : Link n => gaugeHaar)

-- Literal donor gammaOp/ grading / spinJ in the ordered Weyl basis.
def gammaSpin : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0,0,0,-I;0,0,-I,0;0,I,0,0;I,0,0,0],
    !![0,0,0,-1;0,0,1,0;0,1,0,0;-1,0,0,0],
    !![0,0,-I,0;0,0,0,I;I,0,0,0;0,-I,0,0],
    !![0,0,1,0;0,0,0,1;1,0,0,0;0,1,0,0]]
def gradingSpin : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,0,0,0;0,1,0,0;0,0,-1,0;0,0,0,-1]
def spinJ : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,1,0,0;-1,0,0,0;0,0,0,1;0,0,-1,0]
def chargeSpin : Matrix (Fin 4) (Fin 4) ℂ := -spinJ * gradingSpin

def colorBasis : Fin 3 → Mat2 :=
  ![!![0,I;I,0], !![0,1;-1,0], !![I,0;0,-I]]

/-- Adjoint coefficient in the orthonormal real i-Pauli basis. -/
def adjColor (U : SU2) (a b : Fin 3) : ℝ :=
  -(1/2:ℝ) * traceReal
    (colorBasis a * fundamental U * colorBasis b * star (fundamental U))

def liftSpin {n : ℕ} (M : Matrix (Fin 4) (Fin 4) ℂ) : Op n :=
  fun i j => if i.1=j.1 ∧ i.2.2=j.2.2 then M i.2.1 j.2.1 else 0

def chir {n : ℕ} : Op n := liftSpin gradingSpin
def charge {n : ℕ} : Op n := liftSpin chargeSpin

def shift {n : ℕ} [NeZero n] (U : Config n) (μ : Fin 4) : Op n :=
  fun i j => if j.1 = advance i.1 μ ∧ i.2.1=j.2.1 then
    spinSeam i.1 μ * (adjColor (U (i.1,μ)) i.2.2 j.2.2 : ℂ) else 0

def wilsonLap {n : ℕ} [NeZero n] (U : Config n) (μ : Fin 4) : Op n :=
  1 - (1/2:ℂ) • (shift U μ + star (shift U μ))
def wilsonDiff {n : ℕ} [NeZero n] (U : Config n) (μ : Fin 4) : Op n :=
  (1/2:ℂ) • (shift U μ - star (shift U μ))
def wilsonX {n : ℕ} [NeZero n] (U : Config n) : Op n :=
  -1 + ∑ μ : Fin 4, (wilsonLap U μ + liftSpin (gammaSpin μ) * wilsonDiff U μ)
def wilsonH {n : ℕ} [NeZero n] (U : Config n) : Op n := chir * wilsonX U

-- Exact donor Series.lean: slack 1-H²/256, polarity H/16 times binomial series.
def signCoeff : ℕ → ℝ
  | 0 => 1
  | k+1 => ((k:ℝ)+1/2)/((k:ℝ)+1)*signCoeff k

def slack {n : ℕ} (H : Op n) : Op n := 1 - (1/256:ℂ) • H^2
def polarity {n : ℕ} (H : Op n) : Op n :=
  ((1/16:ℂ) • H) * ∑' k : ℕ, (signCoeff k : ℂ) • (slack H)^k
def overlap {n : ℕ} [NeZero n] (U : Config n) : Op n :=
  (1/2:ℂ) • (1 + chir * polarity (wilsonH U))
def massive {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) : Op n :=
  (m:ℂ) • 1 + ((1-m:ℝ):ℂ) • overlap U
def masslessTuning : ℝ := 0
def majoranaMatrix {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) : Op n :=
  charge * massive U m

theorem massive_zero {n : ℕ} [NeZero n] (U : Config n) :
    massive U masslessTuning = overlap U := by
  simp [massive,masslessTuning]

-- Physical ordered label: lex site axes, then donor spin, then adjoint color.
def siteOrder (n : ℕ) : Site n ≃ Fin (n*(n*(n*n))) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
    finProdFinEquiv)).trans finProdFinEquiv
def slotCount (n : ℕ) : ℕ := n*(n*(n*n))*(4*3)
def slotOrder (n : ℕ) : Slot n ≃ Fin (slotCount n) :=
  (Equiv.prodCongr (siteOrder n) finProdFinEquiv).trans finProdFinEquiv
def orderedMatrix {n : ℕ} (A : Op n) : Matrix (Fin (slotCount n)) (Fin (slotCount n)) ℂ :=
  fun i j => A ((slotOrder n).symm i) ((slotOrder n).symm j)

theorem slotCount_eq (n : ℕ) : slotCount n = 12*n^4 := by
  unfold slotCount
  ring

-- Full finite ordered Berezin coefficient: pairs and ALL uncontracted source slots.
-- The modular Fin helper is never wrapped on valid k≤N and 2r+k=N.
def orderedWord (N k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ)
    (f : Fin k → Fin N → ℂ) : ℂ :=
  if hN : N=0 then if k=0 then 1 else 0 else
    if k≤N ∧ (N-k)%2=0 then
      let r := (N-k)/2
      let iAt : ℕ → Fin N := fun i => ⟨i%N, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩
      (∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ):ℂ) *
        (∏ j : Fin k, f j (π (iAt j.val))) *
        (∏ j : Fin r, A (π (iAt (k+2*j.val))) (π (iAt (k+2*j.val+1))))) /
        ((2:ℂ)^r * (Nat.factorial r:ℂ))
    else 0

def pfaffianOrdered (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  orderedWord N 0 A (fun j => Fin.elim0 j)

def fieldWord {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) (k : ℕ)
    (f : Fin k → Slot n → ℂ) : ℂ :=
  orderedWord (slotCount n) k (orderedMatrix (majoranaMatrix U m))
    (fun j i => f j ((slotOrder n).symm i))

def leftSourceCoefficient {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) (k : ℕ)
    (f : Fin k → Slot n → ℂ) : ℂ :=
  (-1:ℂ)^(k*(k-1)/2) * fieldWord U m k f

def vacuum {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) : ℂ :=
  pfaffianOrdered (slotCount n) (orderedMatrix (majoranaMatrix U m))

theorem fieldWord_empty {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) :
    fieldWord U m 0 (fun j => Fin.elim0 j) = vacuum U m := by
  unfold fieldWord vacuum pfaffianOrdered
  congr
  funext j
  exact Fin.elim0 j

-- Bare physical h=1 rows, exact source units and contact ordering kept.
def smearedGluinoRow {n : ℕ} (a : ℝ) (f : Slot n → ℂ) : Slot n → ℂ :=
  fun i => ((a^2 * Real.sqrt a : ℝ):ℂ) * f i
def equationRow {n : ℕ} [NeZero n] (a m : ℝ) (U : Config n)
    (f : Slot n → ℂ) : Slot n → ℂ :=
  fun i => ((a * Real.sqrt a : ℝ):ℂ) * ∑ j : Slot n, f j * massive U m j i

-- Original gauge product and Pf in SAME vacuum denominator, no vacuum refit.
def denominator {n : ℕ} [NeZero n] (β m : ℝ) : ℂ :=
  ∫ U : Config n, (gaugeDensity β U : ℂ) * vacuum U m ∂linkMeasure n
def numerator {n : ℕ} [NeZero n] (β m : ℝ) (k : ℕ)
    (f : Config n → Fin k → Slot n → ℂ) : ℂ :=
  ∫ U : Config n, (gaugeDensity β U : ℂ) * fieldWord U m k (f U) ∂linkMeasure n
def expectation {n : ℕ} [NeZero n] (β m : ℝ) (k : ℕ)
    (f : Config n → Fin k → Slot n → ℂ) : ℂ :=
  numerator β m k f / denominator (n:=n) β m

theorem numerator_empty {n : ℕ} [NeZero n] (β m : ℝ) :
    numerator (n:=n) β m 0 (fun _ j => Fin.elim0 j) =
      denominator (n:=n) β m := by
  simp [numerator,denominator,fieldWord_empty]

theorem expectation_empty {n : ℕ} [NeZero n] (β m : ℝ)
    (h : denominator (n:=n) β m ≠ 0) :
    expectation (n:=n) β m 0 (fun _ j => Fin.elim0 j)=1 := by
  rw [expectation,numerator_empty,div_self h]

-- Actual fixed equal-sided all-four-AP finite massless regulator.
instance (g : Geometry) : NeZero g.n :=
  ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0<2) g.lower)⟩

structure FixedRegulator where
  geometry : Geometry
  spacing : ℝ
  spacing_pos : 0<spacing
  beta : ℝ
  beta_nonneg : 0≤beta

abbrev FixedRegulator.gaugeConfig (r : FixedRegulator) := Config r.geometry.n
abbrev FixedRegulator.slots (r : FixedRegulator) := Slot r.geometry.n

def FixedRegulator.actualD (r : FixedRegulator) (U : r.gaugeConfig) : Op r.geometry.n :=
  massive U masslessTuning

def FixedRegulator.originalDenominator (r : FixedRegulator) : ℂ :=
  denominator (n:=r.geometry.n) r.beta masslessTuning

def FixedRegulator.originalNumerator (r : FixedRegulator) (k : ℕ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) : ℂ :=
  numerator r.beta masslessTuning k f

def FixedRegulator.originalExpectation (r : FixedRegulator) (k : ℕ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) : ℂ :=
  r.originalNumerator k f / r.originalDenominator

def FixedRegulator.physicalFieldRow (r : FixedRegulator) (f : r.slots → ℂ) :
    r.slots → ℂ := smearedGluinoRow r.spacing f

def FixedRegulator.physicalEquationRow (r : FixedRegulator) (U : r.gaugeConfig)
    (f : r.slots → ℂ) : r.slots → ℂ :=
  equationRow r.spacing masslessTuning U f

theorem fixed_massless_literal (r : FixedRegulator) (U : r.gaugeConfig) :
    r.actualD U=overlap U := massive_zero U

theorem fixed_source_vacuum (r : FixedRegulator) :
    r.originalNumerator 0 (fun _ j => Fin.elim0 j)=r.originalDenominator :=
  numerator_empty r.beta masslessTuning

theorem fixed_source_same_denominator (r : FixedRegulator) (k : ℕ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
    r.originalExpectation k f =
      numerator r.beta masslessTuning k f / denominator (n:=r.geometry.n) r.beta masslessTuning := rfl

theorem fixed_empty_expectation (r : FixedRegulator) (h : r.originalDenominator≠0) :
    r.originalExpectation 0 (fun _ j => Fin.elim0 j)=1 := by
  rw [FixedRegulator.originalExpectation,fixed_source_vacuum,div_self h]

#print axioms fixed_massless_literal
#print axioms fixed_source_vacuum
#print axioms fixed_source_same_denominator
#print axioms fixed_empty_expectation
#print axioms massive_zero
#print axioms slotCount_eq
#print axioms fieldWord_empty
#print axioms numerator_empty
#print axioms expectation_empty
end
end XuGap.ActualFiniteSU2OverlapU01
