import GoT.Lib.Band

/-!
# One normalized approximate identity for all members of a finite list
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

open Band

theorem simultaneous (U : PoincareRep H) (z : ι → H) (ε : ℝ) (p : 0 < ε) :
    ∃ f : Test, dist z (fun i => smear U f (z i)) < ε := by
  have c : Continuous fun x : E4 => fun i => U.trans (-x) (z i) :=
    continuous_pi (fun i => (U.trans_continuous (z i)).comp continuous_neg)
  obtain ⟨r,hr,b⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := 0)) (ε/2) (half_pos p)
  let φ : ContDiffBump (0 : E4) := ⟨r/2,r,by linarith,by linarith⟩
  have sm : ContDiff ℝ ∞ fun x => ((φ.normed volume x : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp φ.contDiff_normed
  have cs : HasCompactSupport fun x => ((φ.normed volume x : ℝ) : ℂ) :=
    φ.hasCompactSupport_normed.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
  refine ⟨cs.toSchwartzMap sm,(dist_pi_lt_iff p).mpr (fun i => ?_)⟩
  have ci : Continuous (fun x : E4 => U.trans (-x) (z i)) :=
    (U.trans_continuous (z i)).comp continuous_neg
  have k := φ.dist_normed_convolution_le (μ := volume) (x₀ := 0) (ε := ε/2)
    ci.aestronglyMeasurable
    (fun x hx => ((dist_pi_lt_iff (half_pos p)).mp (b hx) i).le)
  have e : (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun x => U.trans (-x) (z i)) 0 =
      smear U (cs.toSchwartzMap sm) (z i) := by
    rw [smear_apply, convolution]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp
  have q : U.trans 0 (z i) = z i := by
    have a := U.trans_add 0 0 (z i)
    rw [add_zero] at a
    exact ((U.trans 0).injective a).symm
  rw [e,neg_zero,q,dist_comm] at k
  exact k.trans_lt (half_lt_self p)

#print axioms LocalCore.simultaneous
end LocalCore
