import ChargeLimit.HeatControl

/-! Pointwise convergence on all Schwartz inputs gives a continuous
functional. The needed uniform boundedness is a consequence of the
barrelledness of the test space. -/
noncomputable section
open Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Tubes
variable {k : ℕ}

theorem limit_distribution (A : ℕ → Functional k) (h : ∀ φ, CauchySeq fun n => A n φ) :
    ∃ F : Functional k, ∀ φ, Tendsto (fun n => A n φ) atTop (𝓝 (F φ)) := by
  choose F hf using fun φ => cauchySeq_tendsto_of_complete (h φ)
  letI : BarrelledSpace ℂ 𝓢(Bundle k,ℂ) := XuGap.NativeSchwartz.test_barrelled _
  have hb := PolynormableSpace.banach_steinhaus (𝓕:=A)
    (fun φ => (hf φ).isVonNBounded_range ℂ)
  have hc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro φ
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨U,hU,hu⟩ := Metric.equicontinuousAt_iff_pair.mp (hb.equicontinuous φ) _
      (half_pos hε)
    filter_upwards [hU] with ψ hψ
    exact lt_of_le_of_lt (le_of_tendsto ((hf ψ).dist (hf φ))
      (Eventually.of_forall fun n => (hu _ hψ _ (mem_of_mem_nhds hU) n).le)) (half_lt_self hε)
  refine ⟨⟨⟨⟨F,?_⟩,?_⟩,hc⟩,hf⟩
  · intro φ ψ
    exact tendsto_nhds_unique (hf _) (((hf φ).add (hf ψ)).congr
      fun n => (map_add (A n) φ ψ).symm)
  intro c φ
  exact tendsto_nhds_unique (hf _) (((hf φ).const_smul c).congr
    fun n => (map_smul (A n) c φ).symm)

end ChargeLimit.Heat
