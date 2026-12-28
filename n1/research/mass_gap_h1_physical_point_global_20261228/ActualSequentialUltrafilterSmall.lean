import XuGap.FifthPower
noncomputable section
open Filter Topology Set Metric
namespace XuGap
theorem actualSequentialUltrafilter_small (F:ℝ→ℝ)
    (h:∀ (e:ℕ→ℝ), (∀ n,0<e n)→(∀ n,e n≤1)→Tendsto e atTop (𝓝 0)→
      ∀ U:Ultrafilter ℕ,(U:Filter ℕ)≤atTop→Tendsto (fun n=>F (e n)) (U:Filter ℕ) (𝓝 0)) :
    Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) := by
  by_contra hbad
  rw [Metric.tendsto_nhds] at hbad
  push_neg at hbad
  obtain ⟨δ,hδ,hh⟩:=hbad
  have hfreq : ∃ᶠ E:ℝ in 𝓝[>] (0:ℝ),δ≤dist (F E) 0 := by
    simpa only [Filter.Frequently,not_le] using hh
  have hsmall (n:ℕ):∃ E:ℝ,0<E ∧ E<1/((n:ℝ)+1) ∧ δ≤dist (F E) 0 := by
    have he : ∀ᶠ E:ℝ in 𝓝[>] (0:ℝ),0<E ∧ E<1/((n:ℝ)+1) :=
      (show ∀ᶠ E:ℝ in 𝓝[>] (0:ℝ),0<E from self_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity)))
    obtain ⟨E,hb,ha⟩:=(hfreq.and_eventually he).exists
    exact ⟨E,ha.1,ha.2,hb⟩
  choose e he h1 hBad using hsmall
  have hh1 (n:ℕ):e n≤1 := (h1 n).le.trans (by
    apply (div_le_iff₀ (by positivity :0<(n:ℝ)+1)).2
    linarith [Nat.cast_nonneg (α:=ℝ) n])
  have he0 : Tendsto e atTop (𝓝 0) :=
    squeeze_zero (fun n=>(he n).le) (fun n=>(h1 n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  let U:=Ultrafilter.of (atTop:Filter ℕ)
  have hU : (U:Filter ℕ)≤atTop:=Ultrafilter.of_le _
  have hT := h e he hh1 he0 U hU
  have hev := (Metric.tendsto_nhds.mp hT) δ hδ
  obtain ⟨n,hn⟩:=hev.exists
  exact (not_lt_of_ge (hBad n)) hn
#print axioms XuGap.actualSequentialUltrafilter_small
end XuGap
