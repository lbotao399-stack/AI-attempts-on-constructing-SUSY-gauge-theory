import TurnProjection

/-!
# Remove only the output integral on a raw current draw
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
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable [NeZero n] [NeZero m]
variable {X : Density n} {D : Layer n m} {d : Draw n m}
variable {F G : Set (Site n)} {H J : Set (Site m)}
variable {s c y r ρ : ℝ}
theorem Draw.raw_at (b : d.raw) (h : ∀ U, spinRows (D.S U))
    (X : Density n) (H J : Set (Site m)) (U : Config n) :
    (∫ V, areaProbe H J (d.sum D X U V) ∂linkMeasure m) =
      retained (D.S U) H J (X.v U) := by
  have t (V) : areaProbe H J (d.sum D X U V) =
      retained (D.S U) H J (X.v U) * d.bond.read U V := by
    rw [d.area D h]
    simp only [b _ _ _,mul_comm _ (retained _ _ _ _),←Finset.mul_sum]
    rfl
  simp_rw [t]
  rw [integral_const_mul,d.bond.unit,mul_one]

theorem Draw.full (b : d.raw) (h : ∀ U, spinRows (D.S U))
    (z : ∀ U, inRange (D.S U) ρ) (p : coversRegion F H ρ) (t : coversRegion G J ρ)
    (u : ∀ U, pairCone (X.v U)) :
    areaMass (d.forward D X) H J ≤
      ∫ U, bothRows (D.S U) F G (X.v U) ∂linkMeasure n := by
  have i : Integrable (Function.uncurry fun U V => areaProbe H J (d.sum D X U V))
      ((linkMeasure n).prod (linkMeasure m)) :=
    (areaProbe H J).integrable_comp (d.sum_int D X)
  have j : Integrable (fun U => bothRows (D.S U) F G (X.v U)) (linkMeasure n) :=
    sumProbe.int X (mixColumns.cont D.cont _) (mixColumns.cont D.cont _)
  rw [areaMass]
  simp_rw [d.area_held]
  rw [←integral_integral_swap i]
  apply integral_mono i.integral_prod_left j
  intro U
  dsimp only [Function.uncurry]
  rw [Draw.raw_at b h]
  exact retained.full (z U) p t (u U)

theorem Draw.strict (b : d.raw) (h : ∀ U, spinRows (D.S U))
    (z : ∀ U, inRange (D.S U) ρ) (p : coversRegion F H ρ) (t : coversRegion G J ρ)
    (w : fromNoise X y) (side : 1 < n) (sep : Disjoint F G)
    (e : c^2+s^2=1) (q : c ≤ 1) (cost : 8*y*(1-c) ≤ Real.log 2)
    {L : ℕ} [NeZero L] (u : n = m*L) (v : ℝ) (hv : Real.exp v ≤ L)
    (a : D = Layer.smooth n m L u v hv) :
    areaMass (d.forward D X) H J ≤
      (Real.exp v / L * tileFactor L s)^2 * areaMass X F G := by
  apply (Draw.full b h z p t w.positive).trans
  subst n D
  exact w.both side e q cost sep v

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Draw.raw_at
#print axioms XuGap.MagneticGrid.Centered.Draw.full
#print axioms XuGap.MagneticGrid.Centered.Draw.strict

/-!
# A strict coefficient for every finite native noise strength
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
variable {y c s : ℝ}
def turnCos (y : ℝ) :=
  if 8*y ≤ Real.log 2 then 0 else 1 - Real.log 2/(8*y)

def turnSin (y : ℝ) := Real.sqrt (1 - turnCos y ^ 2)

theorem turnCos.bounds (y : ℝ) : 0 ≤ turnCos y ∧ turnCos y < 1 ∧
    8*y*(1-turnCos y) ≤ Real.log 2 := by
  unfold turnCos
  split_ifs with h
  · simpa using h
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have t : 0 < 8*y := p.trans (lt_of_not_ge h)
  refine ⟨sub_nonneg.mpr (div_le_one t |>.mpr (le_of_not_ge h)),
    sub_lt_self _ (div_pos p t),?_⟩
  rw [sub_sub_cancel,mul_div_cancel₀ _ t.ne']

theorem turnSin.pos (y : ℝ) : 0 < turnSin y := by
  obtain ⟨a,b,_⟩ := turnCos.bounds y
  exact Real.sqrt_pos.2 (by nlinarith)

theorem turnCos.circle (y : ℝ) : turnCos y ^ 2 + turnSin y ^ 2 = 1 := by
  obtain ⟨a,b,_⟩ := turnCos.bounds y
  rw [turnSin,Real.sq_sqrt (by nlinarith : 0 ≤ 1-turnCos y ^ 2),add_sub_cancel]

theorem tileShare.pos (p : 1 < m) : 0 < tileShare m := by
  apply sub_pos.mpr
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast p) (by decide : (4:ℕ) ≠ 0))

def nativeFactor (m : ℕ) (y : ℝ) := tileFactor m (turnSin y)

theorem nativeFactor.pos (m : ℕ) [NeZero m] (y : ℝ) : 0 < nativeFactor m y :=
  tileFactor.pos m (turnCos.circle y)

theorem nativeFactor.lt (p : 1 < m) (y : ℝ) : nativeFactor m y < 1 :=
  sub_lt_self 1 (mul_pos (mul_pos (by norm_num) (pow_pos (turnSin.pos y) 2))
    (pow_pos (tileShare.pos p) 2))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.turnCos.bounds
#print axioms XuGap.MagneticGrid.Centered.turnSin.pos
#print axioms XuGap.MagneticGrid.Centered.turnCos.circle
#print axioms XuGap.MagneticGrid.Centered.tileShare.pos
#print axioms XuGap.MagneticGrid.Centered.nativeFactor.pos
#print axioms XuGap.MagneticGrid.Centered.nativeFactor.lt
