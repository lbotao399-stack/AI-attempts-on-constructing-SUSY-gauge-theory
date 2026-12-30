import XuGap.CircleMotion

/-!
# Uniform estimate for the curl on the full shell

The derivative contributes i times the physical transfer radius.
The choice of the two Weyl arguments fixes the order of the curl.
Taking either odd action gives the energy power five.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : ℝ → H →L[ℂ] H} {Ω : H} {S : ℝ}
    {A : CompressedSpinor H} {v : ℂ} {w : Momentum}
    {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H}
    {O V : Type} [Ring O] [Algebra ℂ O] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ShellTranslations P Ω}

def ShellTranslations.curl (T : ShellTranslations P Ω) (A : CompressedSpinor H)
    (χ : CompactTransfer) (u y z : WeylPair) :=
  shellFrequency (T.curlRead A χ u y z)

variable (hv : v ≠ 0)
    (hb : ∀ u, spinRay u 0 = 1 → T.Carries (T.orbit A u))
    (χ : CompactTransfer) (hc : 0 ∉ tsupport χ.f) (u y z : WeylPair)

variable {D : Submodule ℂ H} {U : Superalgebra D} {F : ℝ → H →L[ℂ] H}
    {r : EnergyCut (U.P 0) F}

omit [CompleteSpace H] in
theorem lowShell_estimates {X : ℝ → ℝ → H →L[ℂ] H}
    (d : ShellEstimate P Ω S 5 (3/2) (lowShell X)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ E : ℝ, 0 < E → E ≤ 1/8 → ∀ s : ℝ, 0 < s → s ≤ S →
       ‖X E s‖ ≤ C * E^5 * s^((3:ℝ)/2)) ∧
      ∀ s : ℝ, 0 < s → s ≤ S →
        Tendsto (fun E => ‖P E (X E s Ω)‖ / E^5) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hn,he⟩ := d.bound
  refine ⟨C,hn,fun E hE hu s hs ht => ?_,fun s hs ht => ?_⟩
  · have b := he E hE (by linarith) s hs ht
    rw [lowShell_apply,if_pos hu,show (5:ℝ) = (↑(5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at b
    exact b
  refine (d.strict s hs ht).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with E he'
  rw [lowShell_apply,if_pos (le_of_lt he'),show (5:ℝ) = (↑(5:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]

end XuGap
