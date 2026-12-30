import TurnDraw
import TurnTile

/-!
# Exact quadratic tests after the preceding conditional draw
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix MeasureTheory Filter Topology
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental traceReal gaugeHaar)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_unitaryL)
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
variable {s c y d r : ℝ}
variable [NeZero n] {Y : Density n} {F : Set (Site n)} {g : Config n → κ → Fields n}

def fromNoise (Y : Density n) (y : ℝ) :=
  ∃ (k : ℕ) (_hk : NeZero k) (D : Layer k n) (b : Draw k n) (X : Density k) (ρ : ℝ),
    b.raw ∧ b.y = y ∧ (∀ U, spinRows (D.S U)) ∧ (∀ U, inRange (D.S U) ρ) ∧
    (∀ U, pairCone (X.v U)) ∧ b.forward D X = Y

theorem fromNoise.positive (h : fromNoise Y y) (U : Config n) : pairCone (Y.v U) := by
  obtain ⟨k,hk,D,b,X,ρ,_,rfl,p,r,t,rfl⟩ := h
  exact pairCone.forward b D p r t U

def rotatedTriplet (x : Site n) (d : ℝ) (I : Matrix (Fin 3) (Slot n) ℂ)
    (M : Config n → Matrix (Fin 3) (Slot n) ℂ) :=
  ∀ (v : SU2) U, M (spinSite x v U) = adMatrix v * (M U + turnDiff d I v⁻¹)

theorem fromNoise.point (h : fromNoise Y y) (side : 1 < n) {v : SU2}
    (a : traceReal (fundamental v) = 2*c) (q : c ≤ 1) (cost : 8*y*(1-c) ≤ Real.log 2)
    {x : Site n} (hx : x ∈ F) (hg : ∀ U, plusFamily (g U)) (b : still F g)
    {I : Matrix (Fin 3) (Slot n) ℂ} {M : Config n → Matrix (Fin 3) (Slot n) ℂ}
    (ch : rotatedTriplet x d I M) (U : Config n) :
    let T := fun V => sumProbe (mixColumns (M V) (regionSlots F)) (g V) (Y.v V)
    sumProbe (mixColumns (turnDiff d I v) (regionSlots F)) (g U) (Y.v U) / 2 ≤
      T U + T (spinSite x v U) + T (spinSite x v⁻¹ U) := by
  obtain ⟨k,hk,D,d₀,X,ρ,raw,rfl,p,r,t,rfl⟩ := h
  have H := Draw.turn (U:=U) side raw p r t a q cost x (plus_region F) (hg U) (M U)
    (turnDiff d I v⁻¹) (turnDiff d I v) (turnDiff.symm d I v)
  have e : sumProbe (mixColumns (turnDiff d I v⁻¹) (regionSlots F)) (g U)
      ((d₀.forward D X).v U) = sumProbe (mixColumns (turnDiff d I v) (regionSlots F)) (g U)
        ((d₀.forward D X).v U) := by
    rw [←traceRead.gram,turnDiff.symm,traceRead.gram]
  rw [e] at H
  dsimp only
  rw [b x hx v U, b x hx v⁻¹ U,ch v U,ch v⁻¹ U,inv_inv,
    sumProbe.unitary _ _ _ _ (adjoint_unitaryL v),
    sumProbe.unitary _ _ _ _ (adjoint_unitaryL v⁻¹)]
  exact H

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.fromNoise.positive
#print axioms XuGap.MagneticGrid.Centered.fromNoise.point

/-!
# A paid lower bound on the integrated triplet defect
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix MeasureTheory Filter Topology
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental traceReal gaugeHaar)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_unitaryL)
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
variable {s c y d r : ℝ}
variable [NeZero n] {Y : Density n} {F : Set (Site n)} {g : Config n → κ → Fields n}
def tripletTest (Y : Density n) (F : Set (Site n)) (g : Config n → κ → Fields n)
    (M : Config n → Matrix (Fin 3) (Slot n) ℂ) (U : Config n) :=
  sumProbe (mixColumns (M U) (regionSlots F)) (g U) (Y.v U)

omit [NeZero n] in
theorem tripletTest.int (Y : Density n) (F : Set (Site n))
    (hg : ∀ j, Continuous (fun U => g U j))
    {M : Config n → Matrix (Fin 3) (Slot n) ℂ}
    (c : ∀ i j, Continuous (fun U => M U i j)) :
    Integrable (tripletTest Y F g M) (linkMeasure n) :=
  sumProbe.int Y (mixColumns.cont c _) hg

theorem fromNoise.three (h : fromNoise Y y) (side : 1 < n)
    (e : c^2+s^2=1) (q : c ≤ 1) (cost : 8*y*(1-c) ≤ Real.log 2)
    {x : Site n} (hx : x ∈ F) (hg : ∀ U, plusFamily (g U)) (b : still F g)
    (cg : ∀ j, Continuous (fun U => g U j))
    {I : Matrix (Fin 3) (Slot n) ℂ} {M : Config n → Matrix (Fin 3) (Slot n) ℂ}
    (ch : rotatedTriplet x d I M) (cm : ∀ i j, Continuous (fun U => M U i j)) :
    4/9 * s^2 * d^2 * (∫ U, tripletTest Y F g (fun _ => I) U ∂linkMeasure n) ≤
      ∫ U, tripletTest Y F g M U ∂linkMeasure n := by
  let t (i : Fin 3) := tripletTest Y F g (fun _ => turnDiff d I (pauliTurn e i))
  have it (i : Fin 3) : Integrable (t i) (linkMeasure n) :=
    tripletTest.int Y F cg (fun _ _ => continuous_const)
  have K (i : Fin 3) := integral_turn x (pauliTurn e i)
    (tripletTest.int Y F cg cm) (it i) (h.point side (pauliTurn.trace e i) q cost hx hg b ch)
  have k := Finset.sum_le_sum (s:=univ) fun i _ => K i
  rw [←Finset.sum_div,←integral_finset_sum _ (fun i _ => it i),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at k
  have l (U : Config n) : ∑ i, t i U =
      d^2 * (8*s^2) * tripletTest Y F g (fun _ => I) U :=
    turnDiff.total d e I _ _ _
  simp_rw [l] at k
  rw [integral_const_mul] at k
  push_cast at k
  linarith only [k]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.tripletTest.int
#print axioms XuGap.MagneticGrid.Centered.fromNoise.three
