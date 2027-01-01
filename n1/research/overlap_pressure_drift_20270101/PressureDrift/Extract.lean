import PressureDrift.Bound

/-! If both partition functions stay above the same floor, extract all three limits at this point. No common subsequence across points is needed. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem at_point (size : PartitionSize S) {x T : ℝ} (hx : x ∈ Ioo F.lo F.hi)
    (d i : ℕ) {c : ℕ → ℕ}
    (A : ∀ n, Real.exp (-(vol S d i * T)) ≤ ‖S.F (i*d) (c n) x‖)
    (P : ∀ n, Real.exp (-(vol S d i * T)) ≤ ‖S.FP (i*d) (c n) x‖) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ H r e, LimitsAt S x (i*d) (c ∘ z) H r e ∧ H ≤ T := by
  let V := vol S d i
  have v : 0 < V := pow_pos (Energy.side_pos F.lo _) _
  let m := i*d
  let L := Real.exp (-(V*T))
  have hl : 0 < L := Real.exp_pos _
  obtain ⟨a,t,_,_,h⟩ := secant_rate size
  obtain ⟨M,k⟩ := energy_cap size t (fun j i N x hx => by
    obtain ⟨w,v,h⟩ := h j i N x hx
    exact ⟨w,v.1,h⟩) d i hl
  obtain ⟨U,bd⟩ := size
  let R := Real.exp (U*V)
  let f (n : ℕ) := (‖S.F m (c n) x‖,‖S.FP m (c n) x‖,energy (F.tr x) m (c n))
  have u : x ∈ F.I := Ioo_subset_Icc_self hx
  have w (n : ℕ) : f n ∈ Icc L R ×ˢ Icc L R ×ˢ Icc (-M) M := by
    obtain ⟨r,s⟩ := (bd m (c n)).2.2 _ (VacuumShare.inside S u)
    exact ⟨⟨A n,r⟩,⟨P n,s⟩,abs_le.mp (k (c n) x hx (A n) (P n))⟩
  obtain ⟨⟨b,p,e⟩,w,z,hz,l⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq w
  have bp : 0 < b := hl.trans_le w.1.1
  have pp : 0 < p := hl.trans_le w.2.1.1
  have la : Tendsto (fun n => ‖S.F m (c (z n)) x‖) atTop (𝓝 b) := (continuous_fst.tendsto _).comp l
  have lp := (continuous_snd.tendsto _).comp l
  have lb : Tendsto (fun n => ‖S.FP m (c (z n)) x‖) atTop (𝓝 p) := (continuous_fst.tendsto _).comp lp
  refine ⟨z,hz,-Real.log b/V,p/b,e,⟨div_pos pp bp,?_,?_,(continuous_snd.tendsto _).comp lp⟩,?_⟩
  · change Tendsto _ _ (𝓝 (Real.exp (-(V*(-Real.log b/V)))))
    rw [mul_div_cancel₀ _ v.ne',neg_neg,Real.exp_log bp]
    exact la.congr' (Eventually.of_forall fun n => norm_F (S := S) u m (c (z n)))
  · refine (lb.div la bp.ne').congr' (Eventually.of_forall fun n => ?_)
    exact ((raw_identity F x m (c (z n))).trans (ratio_eq S u m (c (z n)))).symm
  · have h : -(V*T) ≤ Real.log b := (Real.le_log_iff_exp_le bp).mpr w.1.1
    exact (div_le_iff₀ v).mpr (by linarith)

end PressureDrift

#print axioms PressureDrift.at_point
