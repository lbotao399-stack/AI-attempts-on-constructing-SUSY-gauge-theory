import FirstPeriod.First

/-! Upgrade the absence of a common zero subsequence, using only strict positivity at early cutoffs. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

def Survives (I : Set ℝ) (F : ℕ → ℂ → ℂ) : Prop :=
  ¬ ∃ c : ℕ → ℕ, StrictMono c ∧
    ∀ x ∈ I, Tendsto (fun n => ‖F (c n) x‖) atTop (𝓝 0)

theorem all_cutoffs {I : Set ℝ} {F : ℕ → ℂ → ℂ} {x : ℝ} (hx : x ∈ I)
    (pos : ∀ N, 0 < ‖F N x‖) (h : Survives I F) :
    ∃ b : ℝ, 0 < b ∧ ∀ N, ∃ y ∈ I, b ≤ ‖F N y‖ := by
  by_contra! bad
  have unbounded (k m : ℕ) : ∃ N ≥ m, ∀ y ∈ I, ‖F N y‖ < 1 / ((k : ℝ) + 1) := by
    obtain ⟨a, ha, small⟩ := exists_pos_le pos m
    obtain ⟨N, low⟩ := bad (min a (1 / ((k : ℝ) + 1))) (lt_min ha (by positivity))
    refine ⟨N, ?_, fun y hy => (low y hy).trans_le (min_le_right _ _)⟩
    exact le_of_not_gt fun hm => (not_le.mpr ((low x hx).trans_le (min_le_left _ _))) (small _ hm)
  choose w hw low using unbounded
  let c : ℕ → ℕ := Nat.rec (w 0 0) (fun k prev => w (k+1) (prev+1))
  have hc : StrictMono c := strictMono_nat_of_lt_succ fun k => hw (k+1) (c k+1)
  apply h
  refine ⟨c, hc, fun y hy => squeeze_zero (fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat⟩
  rintro (_|k)
  · exact (low 0 0 y hy).le
  · exact (low (k+1) (c k+1) y hy).le

theorem survives_A (h : Noncollapse S) (t : TwistBound S) :
    Survives fam.I (S.F 0) := by
  rintro ⟨c,hc,zero⟩
  apply h
  refine ⟨c, hc, fun x hx => tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩⟩
  · exact Eventually.of_forall fun n => hb.trans_le (norm_nonneg _)
  · filter_upwards [(zero x hx).eventually (gt_mem_nhds (half_pos hb)),
        hc.tendsto_atTop.eventually (t 0 x hx (b/2) (half_pos hb))] with n hn ht
    rw [norm_FP hx]
    change ‖S.F 0 (c n) x‖ < b/2 at hn
    rw [norm_F hx] at hn
    exact ht.trans_lt (by linarith)

end FirstPeriod

#print axioms FirstPeriod.all_cutoffs
#print axioms FirstPeriod.survives_A
