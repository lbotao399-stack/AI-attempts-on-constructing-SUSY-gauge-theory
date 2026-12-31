import ChargeLimit.ContactLocal
import SchwartzKernel.Basic

/-! A single finite Schwartz order controls the complete family as
soon as its values are bounded on each joint test. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {u β : ι → ℝ} {z : ι → ℂ}
variable {c : SU2 → ℝ} {i k : Fin 4} {A B : ι → ℂ}
variable {m j : ℕ}

open SchwartzKernel

lemma common_order {G : ι → Dual} (hb : ∀ f, Bornology.IsBounded (Set.range fun r => G r f)) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r f, ‖G r f‖ ≤ C * sn m f := by
  letI := XuGap.NativeSchwartz.test_barrelled (Points 2)
  have he := PolynormableSpace.banach_steinhaus (𝓕:=G)
    (fun p => (NormedSpace.isVonNBounded_iff ℂ).mpr (hb p))
  obtain ⟨U,hU,hd⟩ := Metric.equicontinuousAt_iff_pair.mp
    (he.equicontinuous 0) 1 zero_lt_one
  obtain ⟨s,ε,hε,hs⟩ :=
    ((schwartz_withSeminorms ℂ (Points 2) ℂ).mem_nhds_iff 0 U).mp hU
  obtain ⟨m,hm⟩ := sup_le_sn (V:=Points 2) s
  have hh (g : 𝓢(Points 2,ℂ)) (hg : sn m g < ε) (r : ι) : ‖G r g‖ < 1 := by
    have hmem : g ∈ U := by
      apply hs
      rw [Seminorm.mem_ball,sub_zero]
      exact (hm g).trans_lt hg
    simpa only [Function.comp_apply,map_zero,dist_zero_right] using hd g hmem 0 (mem_of_mem_nhds hU) r
  refine ⟨m,2/ε,by positivity,fun r f => ?_⟩
  have hn := sn_nonneg m f
  rcases hn.eq_or_lt with hz|hp
  · have hf : f = 0 := by
      ext x
      exact norm_le_zero_iff.mp ((norm_le_sn m f x).trans_eq hz.symm)
    rw [hf,map_zero,norm_zero,map_zero,mul_zero]
  let t := ε/(2*sn m f)
  have ht : 0 < t := by unfold t; positivity
  have h := hh ((t:ℂ) • f) (by
    rw [map_smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    unfold t
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hε hp]) r
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at h
  unfold t at h
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hε]
  linarith

end ChargeLimit.Contact
