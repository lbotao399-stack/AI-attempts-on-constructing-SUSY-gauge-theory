import TurnLaw
import LossPlacement

/-!
# Sum over sites, spins and colors of a single fixed projection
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
variable {Y : Density n} {F : Set (Site n)} {g : Config n → κ → Fields n}
def rowTest (Y : Density n) (F : Set (Site n)) (g : Config n → κ → Fields n)
    (M : Config n → Matrix ι (Slot n) ℂ) (U : Config n) :=
  sumProbe (mixColumns (M U) (regionSlots F)) (g U) (Y.v U)

theorem rowTest.int (Y : Density n) (F : Set (Site n))
    (hg : ∀ j, Continuous (fun U => g U j))
    {M : Config n → Matrix ι (Slot n) ℂ}
    (c : ∀ i j, Continuous (fun U => M U i j)) :
    Integrable (rowTest Y F g M) (linkMeasure n) :=
  sumProbe.int Y (mixColumns.cont c _) hg

theorem rowTest.split (Y : Density n) (F : Set (Site n)) (g : Config n → κ → Fields n)
    (M : Config n → Op n) (U : Config n) :
    rowTest Y F g M U = ∑ x, ∑ j : Fin 4, tripletTest Y F g (fun V => triplet x j (M V)) U := by
  simp only [rowTest,tripletTest,sumProbe.eval]
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => Fintype.sum_prod_type _

theorem rowTest.integral (Y : Density n) (F : Set (Site n))
    (hg : ∀ j, Continuous (fun U => g U j))
    {M : Config n → Op n} (c : ∀ i j, Continuous (fun U => M U i j)) :
    (∫ U, rowTest Y F g M U ∂linkMeasure n) =
      ∑ x, ∑ j : Fin 4, ∫ U, tripletTest Y F g (fun V => triplet x j (M V)) U ∂linkMeasure n := by
  have l (x : Site n) (j : Fin 4) :
      Integrable (tripletTest Y F g (fun V => triplet x j (M V))) (linkMeasure n) :=
    tripletTest.int Y F hg (fun i k => c (x,j,i) k)
  simp_rw [rowTest.split]
  rw [integral_finset_sum _ (fun x _ => integrable_finset_sum _ (fun j _ => l x j))]
  exact sum_congr rfl fun x _ => integral_finset_sum _ (fun j _ => l x j)

theorem rowTest.one (Y : Density n) (F : Set (Site n)) (g : Config n → κ → Fields n) (U : Config n) :
    rowTest Y F g (fun _ => (1 : Op n)) U = sumProbe (regionSlots F) (g U) (Y.v U) := by
  have e : mixColumns (1 : Op n) (regionSlots F) = regionSlots F := by
    ext i; simp [mixColumns,Matrix.one_apply]
  rw [rowTest,e]

theorem tripletTest.off (Y : Density n) {x : Site n} (hx : x ∉ F) (j : Fin 4)
    (g : Config n → κ → Fields n) (U : Config n) :
    tripletTest Y F g (fun _ => triplet x j (1 : Op n)) U = 0 := by
  have e (i : Fin 3) : mixColumns (triplet x j (1 : Op n)) (regionSlots F) i = 0 := by
    have r : mixColumns (1 : Op n) (regionSlots F) = regionSlots F := by
      ext i; simp [mixColumns,Matrix.one_apply]
    change mixColumns (1 : Op n) (regionSlots F) (x,j,i) = 0
    rw [r]
    simp [regionSlots,hx]
  simp [tripletTest,sumProbe.eval,e,response_at_zero]

theorem fromNoise.region [NeZero n] (h : fromNoise Y y) (side : 1 < n)
    (e : c^2+s^2=1) (q : c ≤ 1) (cost : 8*y*(1-c) ≤ Real.log 2)
    (hg : ∀ U, plusFamily (g U)) (b : still F g) (cg : ∀ j, Continuous (fun U => g U j))
    {M : Config n → Op n} (cm : ∀ i j, Continuous (fun U => M U i j))
    (ch : ∀ x j, rotatedTriplet x d (triplet x j 1) (fun V => triplet x j (M V))) :
    4/9 * s^2 * d^2 * (∫ U, sumProbe (regionSlots F) (g U) (Y.v U) ∂linkMeasure n) ≤
      ∫ U, rowTest Y F g M U ∂linkMeasure n := by
  simp_rw [←rowTest.one Y F g]
  rw [rowTest.integral Y F cg (M:=fun _ => 1) (fun _ _ => continuous_const),
    rowTest.integral Y F cg cm,Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hx : x ∈ F
  · exact h.three side e q cost hx hg b cg (ch x j) (fun i k => cm (x,j,i) k)
  simp_rw [tripletTest.off Y hx]
  rw [integral_zero,mul_zero]
  exact integral_nonneg fun U => sumProbe.nonneg (h.positive U) ((plus_region F).mix _) (hg U)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rowTest.int
#print axioms XuGap.MagneticGrid.Centered.rowTest.split
#print axioms XuGap.MagneticGrid.Centered.rowTest.integral
#print axioms XuGap.MagneticGrid.Centered.rowTest.one
#print axioms XuGap.MagneticGrid.Centered.tripletTest.off
#print axioms XuGap.MagneticGrid.Centered.fromNoise.region

/-!
# Averaging the positive reading without propagating a changed row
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

open Matrix
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
variable {a : State n} {f : ι → Fields n} {g : κ → Fields n}
variable {p b c r : ℝ}
variable {α : Type} [Fintype α] [Nonempty α]

omit [Fintype ι] in
theorem meanRows.scatter (P : α → Matrix τ ι ℂ) :
    meanRows (fun q => (P q - meanRows P)ᴴ * (P q - meanRows P)) =
      meanRows (fun q => (P q)ᴴ * P q) - (meanRows P)ᴴ * meanRows P := by
  simp only [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]
  rw [meanRows.sub,meanRows.sub,meanRows.sub,meanRows.right,meanRows.star,
    meanRows.left,mean_const,sub_self,sub_zero]

theorem sumProbe.jensen (x : pairCone a) (h : plusFamily f) (q : plusFamily g)
    (P : α → Matrix τ ι ℂ) :
    sumProbe (mixColumns (meanRows P) f) g a ≤
      (Fintype.card α:ℝ)⁻¹ * ∑ j, sumProbe (mixColumns (P j) f) g a := by
  have e := congrArg (traceRead a f g) (meanRows.scatter P)
  rw [traceRead.mean,map_sub,traceRead.mean] at e
  simp_rw [traceRead.gram] at e
  rw [←sub_nonneg,←e]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
    sumProbe.nonneg x (h.mix _) q)

theorem sumProbe.residual [DecidableEq ι] [DecidableEq τ] (f : ι → Fields n)
    (g : κ → Fields n) (a : State n) (P : Matrix τ ι ℂ) (u : scaledRows P r) :
    sumProbe (mixColumns (rowResidual r P P) f) g a =
      r * (r * sumProbe f g a - sumProbe (mixColumns P f) g a) := by
  have e := congrArg (traceRead a f g) (rowResidual.product P P u)
  rw [sub_add_cancel,traceRead.scale,map_sub,traceRead.scale,traceRead.one,
      traceRead.gram,traceRead.gram] at e
  exact e

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.meanRows.scatter
#print axioms XuGap.MagneticGrid.Centered.sumProbe.jensen
#print axioms XuGap.MagneticGrid.Centered.sumProbe.residual
