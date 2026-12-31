import VacuumShare.Finite

/-! At one fixed period the holomorphic bounds turn the original additive twist comparison into a uniform additive bound. No denominator is divided out. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace VacuumShare

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

theorem uniform_twist (size : PartitionSize S) (tw : TwistBound S)
    (i : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ N in atTop, ∀ x ∈ F.I, ‖S.FP i N x‖ ≤ ‖S.F i N x‖ + ε := by
  by_contra miss
  obtain ⟨c,hc,k⟩ := extraction_of_frequently_atTop (not_eventually.mp miss)
  push_neg at k
  choose x hx b using k
  obtain ⟨M,h⟩ := size
  let U (n : ℕ) (z : ℂ) := S.FP i (c n) z - S.F i (c n) z
  obtain ⟨s,hs,G,w⟩ := Recon.Family.montel S.R (fun _ n => U n)
    (fun _ => Real.exp (M*S.L i^4) + Real.exp (M*S.L i^4)) S.pos (by
      intro j n
      obtain ⟨a,d,l⟩ := h i (c n)
      exact ⟨d.sub a,fun z hz => (norm_sub_le _ _).trans
        (add_le_add (l z hz).2 (l z hz).1)⟩)
  obtain ⟨y,hy,t⟩ := Recon.FamLim.limit (fun n => x (s n)) (fun n => hx (s n))
  have z := inside S hy
  have id (n : ℕ) (v : ℝ) (hv : v ∈ F.I) :
      (U n v).re = ‖S.FP i (c n) v‖ - ‖S.F i (c n) v‖ := by
    rw [norm_FP hv,norm_F hv]
    unfold U
    rw [Complex.sub_re,S.FP_eq _ _ _ hv,S.F_eq _ _ _ hv,
      Complex.ofReal_re,Complex.ofReal_re]
  have lo : ε ≤ (G 0 y).re := by
    apply ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp (Recon.FamLim.moving (w 0).2 (w 0).1 z t))
    intro n
    change ε ≤ (U (s n) (x (s n))).re
    rw [id _ _ (hx (s n))]
    linarith [b (s n)]
  have hi : (G 0 y).re ≤ ε/2 := by
    apply le_of_tendsto (real_limit ((w 0).2.tendsto_at z))
    filter_upwards [(hc.comp hs).tendsto_atTop.eventually (tw i y hy (ε/2) (half_pos p))] with n hn
    rw [id _ _ hy,norm_FP hy,norm_F hy]
    exact sub_le_iff_le_add'.mpr hn
  linarith

end VacuumShare

#print axioms VacuumShare.uniform_twist
