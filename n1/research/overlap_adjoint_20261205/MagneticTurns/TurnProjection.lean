import TurnSum

/-!
# A strict projection loss for every single placement in the archive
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
variable [NeZero n] [NeZero m]
variable {Y : Density (n*m)} {F : Set (Site (n*m))}
variable {g : Config (n*m) → κ → Fields (n*m)}

def tileFactor (m : ℕ) (s : ℝ) := 1 - 4/9 * s^2 * tileShare m ^ 2

theorem tileFactor.pos (m : ℕ) [NeZero m] (e : c^2+s^2 = 1) : 0 < tileFactor m s := by
  have u : 1 ≤ (m:ℝ)^4 := one_le_pow₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ m))
  have v : 0 ≤ tileShare m := sub_nonneg.mpr (inv_le_one_of_one_le₀ u)
  have w : tileShare m ≤ 1 := sub_le_self _ (by positivity)
  have k : tileShare m ^ 2 ≤ 1 := by nlinarith
  unfold tileFactor
  nlinarith [sq_nonneg c,mul_le_mul_of_nonneg_left k (sq_nonneg s)]

theorem turnCost {a b r s u : ℝ} (p : 0 < r)
    (h : 4/9*s^2*(r*u)^2 * a ≤ r * (r*a - b)) :
    b ≤ r * (1 - 4/9*s^2*u^2) * a := by
  apply le_of_mul_le_mul_left _ p
  linarith only [h]

omit [NeZero n] [NeZero m] in
theorem residual_cont {A : Config n → Matrix (Slot m) (Slot n) ℂ} (r : ℝ)
    (c : ∀ i j, Continuous (fun U => A U i j)) (i j : Slot n) :
    Continuous (fun U => rowResidual r (A U) (A U) i j) := by
  simp only [rowResidual,Matrix.sub_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  exact continuous_const.sub (continuous_finset_sum _ fun k _ => (c k i).star.mul (c k j))

theorem fromNoise.placement (h : fromNoise Y y) (side : 1 < n*m)
    (e : c^2+s^2=1) (q : c ≤ 1) (cost : 8*y*(1-c) ≤ Real.log 2)
    (hg : ∀ U, plusFamily (g U)) (b : still F g) (cg : ∀ j, Continuous (fun U => g U j))
    (z : ℝ) (t : Placement m) :
    (∫ U, rowTest Y F g (fun V => shiftedRows n m z V t) U ∂linkMeasure (n*m)) ≤
      Real.exp z / m * tileFactor m s *
        (∫ U, sumProbe (regionSlots F) (g U) (Y.v U) ∂linkMeasure (n*m)) := by
  let r := Real.exp z / m
  let P := fun V => shiftedRows n m z V t
  let R := fun V => rowResidual r (P V) (P V)
  have h₁ : ∀ i j, Continuous (fun U => P U i j) := shifted_continuous z t
  have h₂ : ∀ i j, Continuous (fun U => R U i j) := residual_cont r h₁
  have u := h.region (d:=r*tileShare m) side e q cost hg b cg h₂
    (fun x j v U => triplet.placement z U t x j v)
  have k (U) : rowTest Y F g R U =
      r * (r * sumProbe (regionSlots F) (g U) (Y.v U) - rowTest Y F g P U) :=
    sumProbe.residual _ _ _ _ (shifted_gram z U t)
  have l : Integrable (fun U => sumProbe (regionSlots F) (g U) (Y.v U)) (linkMeasure (n*m)) :=
    sumProbe.int Y (fun _ => continuous_const) cg
  simp_rw [k] at u
  rw [integral_const_mul,integral_sub (l.const_mul r) (rowTest.int Y F cg h₁),
    integral_const_mul] at u
  exact turnCost (div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (NeZero.pos m))) u

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.tileFactor.pos
#print axioms XuGap.MagneticGrid.Centered.turnCost
#print axioms XuGap.MagneticGrid.Centered.residual_cont
#print axioms XuGap.MagneticGrid.Centered.fromNoise.placement

/-!
# Sharp transport of a single masked input through the mean tile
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
variable [NeZero n] [NeZero m]
variable {Y : Density (n*m)} {F G : Set (Site (n*m))}
variable {g : Config (n*m) → κ → Fields (n*m)}
omit [NeZero n] [NeZero m] in
theorem sumProbe.fixed_int (Y : Density n) (F : Set (Site n))
    {g : Config n → κ → Fields n} (cg : ∀ j, Continuous (fun U => g U j)) :
    Integrable (fun U => sumProbe (regionSlots F) (g U) (Y.v U)) (linkMeasure n) :=
  sumProbe.int Y (fun _ => continuous_const) cg

theorem shifted.int (Y : Density (n*m)) (F : Set (Site (n*m)))
    (cg : ∀ j, Continuous (fun U => g U j)) (z : ℝ) (t : Placement m) :
    Integrable (rowTest Y F g (fun V => shiftedRows n m z V t)) (linkMeasure (n*m)) :=
  rowTest.int Y F cg (shifted_continuous z t)

theorem fromNoise.average (h : fromNoise Y y) (side : 1 < n*m)
    (e : c^2+s^2=1) (q : c ≤ 1) (cost : 8*y*(1-c) ≤ Real.log 2)
    (hg : ∀ U, plusFamily (g U)) (b : still F g) (cg : ∀ j, Continuous (fun U => g U j))
    (z : ℝ) :
    (∫ U, rowTest Y F g (smoothRows n m z) U ∂linkMeasure (n*m)) ≤
      Real.exp z / m * tileFactor m s *
        (∫ U, sumProbe (regionSlots F) (g U) (Y.v U) ∂linkMeasure (n*m)) := by
  let N := Fintype.card (Placement m)
  let u := fun t => rowTest Y F g (fun V => shiftedRows n m z V t)
  have i : ∀ t, Integrable (u t) (linkMeasure (n*m)) := shifted.int Y F cg z
  have j : Integrable (fun U => (N:ℝ)⁻¹ * ∑ t, u t U) (linkMeasure (n*m)) :=
    (integrable_finset_sum univ (fun t _ => i t)).const_mul _
  have p := integral_mono (rowTest.int Y F cg (smooth_continuous z)) j
    (fun U => sumProbe.jensen (h.positive U) (plus_region F) (hg U) (shiftedRows n m z U))
  rw [integral_const_mul,integral_finset_sum _ (fun t _ => i t)] at p
  have k := Finset.sum_le_sum (s:=univ) fun t _ => h.placement side e q cost hg b cg z t
  rw [sum_const,card_univ,nsmul_eq_mul] at k
  have a : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply p.trans
  refine (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans ?_
  rw [show (Fintype.card (Placement m):ℝ) = (N:ℝ) by rfl,inv_mul_cancel_left₀ a]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.sumProbe.fixed_int
#print axioms XuGap.MagneticGrid.Centered.shifted.int
#print axioms XuGap.MagneticGrid.Centered.fromNoise.average

/-!
# The product of two strict factors on a single draw for disjoint supports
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
variable [NeZero n] [NeZero m]
variable {Y : Density (n*m)} {F G : Set (Site (n*m))}
variable {g : Config (n*m) → κ → Fields (n*m)}
def bothRows (A : Matrix (Slot m) (Slot n) ℂ) (F G : Set (Site n)) :=
  sumProbe (mixColumns A (regionSlots F)) (mixColumns A (regionSlots G))

theorem fromNoise.both (h : fromNoise Y y) (side : 1 < n*m)
    (e : c^2+s^2=1) (q : c ≤ 1) (cost : 8*y*(1-c) ≤ Real.log 2)
    (sep : Disjoint F G) (z : ℝ) :
    (∫ U, bothRows (smoothRows n m z U) F G (Y.v U) ∂linkMeasure (n*m)) ≤
      (Real.exp z / m * tileFactor m s)^2 * areaMass Y F G := by
  let A := smoothRows n m z
  let J := fun U => mixColumns (A U) (regionSlots G)
  have v := h.average side e q cost (g:=J) (fun _ => (plus_region G).mix _)
    (still.rows z sep) (mixColumns.cont (smooth_continuous z) _) z
  have w := h.average side e q cost (g:=fun _ => regionSlots F) (fun _ => plus_region F)
    (still.fixed G _) (fun _ => continuous_const) z
  have p (U) : sumProbe (regionSlots F) (J U) (Y.v U) =
      rowTest Y G (fun _ => regionSlots F) A U := sumProbe.swap _ _ _
  have u (U) : sumProbe (regionSlots G) (regionSlots F) (Y.v U) =
      densityAt Y F G U := sumProbe.swap _ _ _
  simp_rw [p] at v
  simp_rw [u] at w
  rw [sq,mul_assoc]
  exact v.trans (mul_le_mul_of_nonneg_left w
    (mul_nonneg (by positivity) (tileFactor.pos m e).le))

omit [NeZero n] [NeZero m] in
theorem retained.full {F G : Set (Site n)} {H J : Set (Site m)} {r : ℝ}
    {A : Matrix (Slot m) (Slot n) ℂ} (a : inRange A r)
    (p : coversRegion F H r) (t : coversRegion G J r) {X : State n} (q : pairCone X) :
    retained A H J X ≤ bothRows A F G X := by
  have w := sumProbe.erase q ((plus_region F).mix A) (a.taken_plus J) _ (region_column p a)
  rw [retained,bothRows]
  apply w.trans
  rw [sumProbe.swap X _ (taken A J),sumProbe.swap X _ (mixColumns A (regionSlots G))]
  exact sumProbe.erase q ((plus_region G).mix A) ((plus_region F).mix A) _ (region_column t a)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.fromNoise.both
#print axioms XuGap.MagneticGrid.Centered.retained.full
