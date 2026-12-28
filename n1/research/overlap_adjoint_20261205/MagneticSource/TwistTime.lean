import TwistRows

/-!
# One vacuum patch valid before either limit
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {S : MagneticScales} {K : ℕ} {U : Config S.n} {B D : ℝ} {s : Selection}
variable {d : Band U B} {m : ℕ} {Z : Reading d m}
variable {L : List Stencil} {z : Increments S.n} {b e : ℝ}
variable {x W R J r C a : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e}
variable {q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4)}
variable {V : Config S.n}

def vacuumD : ℝ := flat_loops.choose
def vacuumPath : ℝ := uniform_price.choose
def vacuumB (C a : ℝ) := totalPrice vacuumD (vacuumPrice C a)

theorem vacuumD_pos : 0 < vacuumD := flat_loops.choose_spec.1

theorem vacuum_path : pathPrice vacuumPath := uniform_price.choose_spec.2

theorem vacuum_loops (t : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) :
    loops (seam V) (vacuumD*(S.n:ℝ)⁻¹^2) := flat_loops.choose_spec.2 S.n V t

theorem vacuum_time (C a : ℝ) (hc : 0 ≤ C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
       nativeTime vacuumD (vacuumPrice C a) n ∧ flatLate (vacuumB C a) vacuumPath n := by
  obtain ⟨N,h⟩ := native_delay vacuumD (vacuumPrice C a)
  obtain ⟨M,b⟩ := exists_nat_gt (flatPrice * (2*vacuumB C a+vacuumPath+1))
  have z : 0 ≤ vacuumB C a := total_price_pos _ _ vacuumD_pos.le
    (rowPrice_nonneg hc (by norm_num))
  refine ⟨max (max N 8) M,?_⟩
  intro n g
  exact ⟨h n (by omega),by omega,z,uniform_price.choose_spec.1.le,
    b.le.trans (Nat.cast_le.mpr (by omega))⟩

structure VacuumTime (S : MagneticScales) (C a r W : ℝ) : Prop where
  sign : nativeTime vacuumD (vacuumPrice C a) S.n
  large : flatLate (vacuumB C a) vacuumPath S.n
  strict : 4*(S.n:ℝ)⁻¹^2 < min (weak S.x) r
  small : W*((S.n:ℝ)^4*(unitGrowth S.x/S.x)) ≤ 1/4

theorem vacuum_eventually (C a r W B : ℝ) (hC : 0 ≤ C) (hr : 0 < r) (hW : 0 ≤ W) :
    ∀ᶠ x : ℝ in atTop, ∀ i : ℕ, ((32*3^i:ℕ):ℝ) ≤ B*blockRadius x →
      ∀ S : MagneticScales, S.x = x → S.n = 32*3^i*3^(periodIndex x i) →
        VacuumTime S C a r W := by
  obtain ⟨N,h⟩ := vacuum_time C a hC
  have u : Tendsto (fun x : ℝ => W*(81*Real.exp (-((Real.log (Real.log x))^2)/2))) atTop (𝓝 0) := by
    simpa using volume_vanish.const_mul W
  filter_upwards [period_delay B 0,weak_and_repair 4 hr,
    target_tendsto.eventually (eventually_ge_atTop (N:ℝ)),
    u.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/4)),eventually_gt_atTop 0] with x g c l y p
  intro i b S sx side
  have t := terminal_side (g i b)
  rw [←side] at t
  have e := h S.n (by exact_mod_cast l.trans t.1)
  refine ⟨e.1,e.2,?_,?_⟩
  · rw [sx]
    exact c _ t.1
  rw [sx]
  exact (mul_le_mul_of_nonneg_left (volume_budget p t.2 _ le_rfl) hW).trans y

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.vacuumD_pos
#print axioms XuGap.MagneticGrid.vacuum_path
#print axioms XuGap.MagneticGrid.vacuum_loops
#print axioms XuGap.MagneticGrid.vacuum_time
#print axioms XuGap.MagneticGrid.vacuum_eventually
