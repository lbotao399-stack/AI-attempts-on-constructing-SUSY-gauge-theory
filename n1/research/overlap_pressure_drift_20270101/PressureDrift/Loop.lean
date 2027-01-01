import PressureDrift.Return

/-! Iterate on a fixed finite number of rows. Restore the original cutoff indices at every step. The index threshold need not be uniform over periods. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

variable {D k M W α τ b : ℝ} {G g : ℕ → ℕ → ℝ → ℝ}

def Near (F : CouplingFamily) (G g : ℕ → ℕ → ℝ → ℝ) (W b : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ N in atTop, Spot F W ε b (G i N) (g i N)

theorem iterate (width : F.lo+4*C ≤ F.hi) (p : 0 < τ) (q' : τ < α) (s : α ≤ C)
    (t : k ≤ 1) (d : 0 < D) (pay : 2*M/(α-τ) ≤ W)
    (a : ∀ᶠ i in atTop, ∀ᶠ N in atTop, Budget F.lo F.hi k M (G i N))
    (e : ∀ᶠ i in atTop, ∀ᶠ N in atTop, Transport F C α k D (g i (N+K)) (g (i+1) N))
    (c : ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ N in atTop, Falls F (G i N) (g i N) W ε)
    (o : Near F G g W (F.lo+3*C)) (n : ℕ) :
    Near F G g W (max (F.lo+C) (F.lo+3*C - n*τ)) := by
  let b (n : ℕ) := max (F.lo+C) (F.lo+3*C - n*τ)
  have lim : Tendsto (fun i : ℕ => i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  have all (n : ℕ) : Near F G g W (b n) := by
    induction n with
    | zero =>
      simpa only [b,Nat.cast_zero,zero_mul,sub_zero,max_eq_right
        (show F.lo+C ≤ F.lo+3*C by linarith)] using o
    | succ n ih =>
      have lo : F.lo+C ≤ b n := le_max_left ..
      have hi : b n ≤ F.lo+3*C :=
        max_le (by linarith) (sub_le_self _ (by positivity))
      have le : b n - τ ≤ b (n+1) := by
        unfold b
        rw [sub_le_iff_le_add]
        apply max_le
        · exact (le_max_left ..).trans (le_add_of_nonneg_right (by positivity))
        · apply le_trans _ (add_le_add (le_max_right ..) le_rfl)
          push_cast
          linarith
      intro ε ep
      have q := div_pos (half_pos ep) d
      filter_upwards [a,e,lim.eventually a,lim.eventually (ih _ q),lim.eventually (c _ q)]
        with i a₀ h a₁ v u
      obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (h.and (a₁.and (v.and u)))
      filter_upwards [a₀,eventually_ge_atTop (n₀+K)] with m w hm
      obtain ⟨h',v',j',u'⟩ := h₀ (m-K) (by omega)
      rw [Nat.sub_add_cancel (by omega : K ≤ m)] at h'
      obtain ⟨x,hx,y,z,r⟩ := one_return width p q' s t d pay lo hi w v' h' u' j'
      exact ⟨x,hx,y.trans le,z,r⟩
  exact all n

theorem reach {n : ℕ} (count : 2*C ≤ n*τ)
    (h : Near F G g W (max (F.lo+C) (F.lo+3*C - n*τ))) :
    Near F G g W (F.lo+C) := by
  rwa [max_eq_left (show F.lo+3*C - n*τ ≤ F.lo+C by linarith)] at h

theorem trial_count (hc : 0 < C) :
    0 < 2*C/801 ∧ 2*C/801 < C/400 ∧ 2*C ≤ (↑(801:ℕ):ℝ)*(2*C/801) := by
  push_cast
  exact ⟨by positivity, by linarith, by linarith⟩

end PressureDrift

#print axioms PressureDrift.iterate
#print axioms PressureDrift.reach
#print axioms PressureDrift.trial_count
