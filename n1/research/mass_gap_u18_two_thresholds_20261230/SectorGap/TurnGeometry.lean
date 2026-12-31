import Recon.Proof.StripTurned
import SectorGap.Bumps

/-!
# From ordered spatial points to the interior of the tube

A quarter turn of the complex boost in direction three sends the
spatial axis to the positive imaginary time axis. Each fixed finite
ordered tuple has an open neighbourhood of allowed support boxes.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix Set GoT GoT.Theory LatticeGap Recon
open Recon.Fixed hiding op

namespace SectorGap.Turn

variable {T : Theory} {n : ℕ}

def quarter : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * I
def space (r : ℝ) : E4 := EuclideanSpace.single 3 r
def clock (r : ℝ) : E4 := EuclideanSpace.single 0 r
def boost (x : Fin n → E4) := cboost 2 quarter (re4 x)

theorem quarter_mem : quarter ∈ Fixed.op := by
  have e : quarter.im = Real.pi/2 := by simp [quarter]
  change 0 < quarter.im ∧ quarter.im < Real.pi
  rw [e]
  exact ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩

theorem boost_axis (a : Fin n → ℝ) : boost (space ∘ a) = euclid (clock ∘ a) := by
  have h : cosh quarter = 0 := by simp [quarter,Complex.cosh_mul_I]
  have g : sinh quarter = I := by simp [quarter,Complex.sinh_mul_I]
  funext i μ
  fin_cases μ <;> simp [boost,cboost,re4,h,g,space,euclid,clock,
    EuclideanSpace.single_apply,mul_comm]

theorem coord (j : Fin n) (μ : Fin 4) : Continuous fun y : Fin n → E4 => y j μ :=
  (EuclideanSpace.proj μ : E4 →L[ℝ] ℝ).continuous.comp (continuous_apply j)

theorem boost_cont : Continuous (boost (n := n)) := by
  refine continuous_pi fun j => continuous_pi fun μ => ?_
  have c (a : Fin 4) : Continuous (fun y : Fin n → E4 => re4 y j a) :=
    Complex.continuous_ofReal.comp (coord j a)
  unfold boost cboost
  split_ifs
  · exact (continuous_const.mul (c _)).add (continuous_const.mul (c _))
  · exact (continuous_const.mul (c _)).add (continuous_const.mul (c _))
  exact c _

open Function Profiles in
theorem wedge {a : Fin n → ℝ} (h : StrictMono a) :
    ∀ᶠ m in atTop, Wedge (test m ∘ (space ∘ a)) := by
  let x := space ∘ a
  have ord : ∀ᶠ y : Fin n → E4 in 𝓝 x, ∀ i j, i < j → |y j 0 - y i 0| < y j 3 - y i 3 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases ij : i < j
    · have e : |x j 0 - x i 0| < x j 3 - x i 3 := by
        simpa [x,space,EuclideanSpace.single_apply] using sub_pos.mpr (h ij)
      have c (μ : Fin 4) := ((coord j μ).sub (coord i μ)).continuousAt (x := x)
      exact ((c 0).abs.eventually_lt (c 3) e).mono fun _ l _ => l
    exact Eventually.of_forall fun _ l => absurd l ij
  filter_upwards [narrow ord] with m hn
  refine ⟨fun i => ?_, fun i j ij u hu v hv => ?_⟩
  · exact HasCompactSupport.intro (isCompact_closedBall (x i) (width m))
      fun y hy => by_contra fun t => hy (small (subset_tsupport _ t))
  · have b := hn (update (update x i u) j v) (fun z => ?_) i j ij
    · simpa only [update_of_ne ij.ne,update_self] using b
    · by_cases zj : z = j
      · subst z; rw [update_self]; exact small hv
      rw [update_of_ne zj]
      by_cases zi : z = i
      · subst z; rw [update_self]; exact small hu
      rw [update_of_ne zi,dist_self]
      exact (width_pos m).le

end SectorGap.Turn

#print axioms SectorGap.Turn.quarter_mem
#print axioms SectorGap.Turn.boost_axis
#print axioms SectorGap.Turn.coord
#print axioms SectorGap.Turn.boost_cont
#print axioms SectorGap.Turn.wedge
