import HeatFlow

/-!
# Projection of a full energy column and growth from the original point estimate
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

open Compose
open Continuum (Ops Point Sector Motion PointFamily Generators Fields Charges hookTests)
variable {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {O : Set Spacetime} {A B U : Ops D} {p i : Bool}

variable {T : ℝ} {Y : ℕ → H →L[ℂ] H} {n : ℕ} {C : ℝ}

theorem heat_project (hg : S.cut 0 Ω = Ω) (ht : 0 < T)
    (h : LiftGrowth (S.cut T) Y n C) (f : TimeTest) (j : ℕ) :
    S.read (heatSlice T j) * (heatCuts hg ht).full Y f =
      ∫ t, f t • (heatCuts hg ht).block Y j t := by
  let V := S.read (heatSlice T j)
  let L := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) V
  let a := heatCuts hg ht
  have eq (k : ℕ) :
      L ((a.transfer h).part f k 0) =
        if j = k then ∫ t, f t • a.block Y k t else 0 := by
    rw [a.term h f k,← L.integral_comp_comm (a.integrable h f k)]
    have e (t : ℝ) :
        L (a.block Y k t) = if j = k then a.block Y k t else 0 := by
      change V * ((heatClock T k).group S t *
        (S.read (heatSlice T k) * Y k * S.cut T) * (heatClock T 0).group S (-t)) = _
      have c : V * (heatClock T k).group S t = (heatClock T k).group S t * V :=
        (S.borel_commute (heatSlice_bdd _ _) ((heatClock T k).phase_bounded t)).eq
      rw [← mul_assoc,← mul_assoc,c,mul_assoc _ V,← mul_assoc V,← mul_assoc V]
      unfold V
      rw [heat_orthogonal]
      split
      · rfl
      simp
    simp only [map_smul,e]
    split <;> simp_all only [if_true,if_false,smul_zero,integral_zero]
  rw [a.full_eq h]
  change L ((a.transfer h).translate f 0) = _
  rw [LowerTransfer.translate,L.map_tsum ((a.transfer h).summable f 0),
    tsum_eq_single (f := fun k => L ((a.transfer h).part f k 0)) j
      (fun k hk => (eq k).trans (if_neg (Ne.symm hk))),eq,if_pos rfl]

def heatRows (A : Point s) (T : ℝ) (j : ℕ) := A.block ((1+(j:ℝ))*T)

theorem heat_rows_growth (cut : ∀ d, 0 < d → S.cut d = s.P d) (ht : 0 < T) (A : Point s) :
    LiftGrowth (S.cut T) (heatRows A T) A.order (A.cost * (1+T)^A.order) := by
  have hp := A.nonneg
  refine ⟨by positivity,?_,?_⟩
  · simp only [heatRows,Nat.cast_zero,add_zero,one_mul,cut T ht,mul_assoc]
    exact (A.restrict ht le_rfl).symm
  intro j
  refine (A.bound (e := (1+(j:ℝ))*T) (by positivity)).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) _) hp

theorem heat_right_slice (cut : ∀ d, 0 < d → S.cut d = s.P d)
    (ht : 0 < T) (A : Ops D) (j : ℕ) (he : 0 < (1+(j:ℝ))*T) :
    S.read (heatSlice T j) * s.right ht.le A =
      S.read (heatSlice T j) * s.compress he.le A * S.cut T := by
  have k : s.right he.le A * s.P T = s.right ht.le A := by
    apply ContinuousLinearMap.ext
    intro v
    change (A.act (s.cut.core he.le (s.P T v)):H) = (A.act (s.cut.core ht.le v):H)
    rw [show s.cut.core he.le (s.P T v) = s.cut.core ht.le v from
      Subtype.ext (s.nest ht.le (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) v)]
  change _ = S.read (heatSlice T j) * (s.P _ * s.right he.le A) * S.cut T
  rw [← mul_assoc,← cut _ he,heat_slice_high S ht,mul_assoc,cut _ ht,k]

#print axioms XuGap.EnergyUnits.heat_project
#print axioms XuGap.EnergyUnits.heat_rows_growth
#print axioms XuGap.EnergyUnits.heat_right_slice

end EnergyUnits
end XuGap
