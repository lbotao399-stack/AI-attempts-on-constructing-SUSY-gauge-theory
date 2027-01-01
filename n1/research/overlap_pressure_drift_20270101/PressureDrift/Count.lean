import PressureDrift.Control
import PressureDrift.Fill

/-! On the original finite lattices the same fixed positive area, with the original sign and a strict drift, suffices for all areas below the full length. The number of steps is fixed before the periods. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

variable {α τ : ℝ}

theorem counted (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (s : α ≤ C)
    (p : 0 < τ) (q : τ < α) (n : ℕ) (count : 2*C ≤ n*τ)
    (size : PartitionSize S) (low : LateFloor S (l*K)) (sign : EnergyNonneg S)
    (shift : Displaced F (l*K) K C α) (area : Sublevel S (l*K) C) :
    AreaTest S (l*K) C (2*C) := by
  obtain ⟨u,comp⟩ := of_sublevel lat size hc width area
  have e : Anchored S (l*K) C hc width := prepare lat size low comp hc width
  obtain ⟨k,r,t,z⟩ := coupling_map lat S width hc s shift
  obtain ⟨M,m,G,a,c⟩ := control size sign (Nat.mul_pos lat.pos hK) e r t
  obtain ⟨η,h,b⟩ := area
  let W := max (2*M/(α-τ)) ((M+1)/η)
  have paid : M < η*W := by
    rw [mul_comm,← div_lt_iff₀ h]
    exact (div_lt_div_of_pos_right (lt_add_one M) h).trans_le (le_max_right ..)
  have o : Near F G (diff S (l*K)) W (F.lo+3*C) := by
    intro ε ep
    have wp := pos_of_mul_pos_right (m.trans paid) h.le
    filter_upwards [a,b ε ep] with i hi fi
    filter_upwards [hi,fi] with N w j
    exact seed hc width t w wp paid j
  have nextRow := iterate width p q s t (by positivity : 0 < (((3:ℝ)^(l*K))^4)) (show 2*M/(α-τ) ≤ W from le_max_left ..)
    a z (c W) o n
  exact fill hc width t m a c (reach count nextRow)

theorem area_all (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (p : 0 < α) (s : α ≤ C)
    (size : PartitionSize S) (low : LateFloor S (l*K)) (sign : EnergyNonneg S)
    (shift : Displaced F (l*K) K C α) (area : Sublevel S (l*K) C) :
    AreaTest S (l*K) C (2*C) := by
  obtain ⟨n,x⟩ := exists_nat_gt (2*C/α)
  have pos : 0 < (n : ℝ) := lt_trans (by positivity) x
  have q : 2*C/n < α := by
    rw [div_lt_iff₀ pos,mul_comm α]
    exact (div_lt_iff₀ p).mp x
  have h : 2*C ≤ (n:ℝ)*(2*C/n) := (mul_div_cancel₀ _ pos.ne').ge
  exact counted lat hK hc width s (by positivity) q n h size low sign shift area

end PressureDrift

#print axioms PressureDrift.counted
#print axioms PressureDrift.area_all
