import Recon.Proof.TableSearch

/-!
# The node `Curl9`: in dimension `9/2` the cohomology has only `C0`, and there are no variations of this weight
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free
open Tab

theorem curl9_a : L2 9 3 (· == 0) = [((0, 0, 1, 0, 0), 3, 1, 0, 0, 3), ((0, 1, 0, 0, 0), 3, 0, 1, 0, 3), ((0, 1, 1, 0, 1), 3, 0, 0, 0, 2),
    ((1, 0, 0, 0, 1), 3, 0, 0, 0, 2)] := by decide +kernel
theorem curl9_b : L3 9 3 (· == 0) = [((1, 0, 0, 0, 1), (1, 0, 0, 0, 1), 1, 0, 0, 0, 1)] := by decide +kernel
theorem curl9_c : L2 8 4 (fun _ => true) = [((3, 0, 0, 0, 2), 3, 0, 0, 0, 2)] := by decide +kernel
theorem curl9_d : L3 8 4 (fun _ => true) = [] := by decide +kernel
theorem C0_eq : C0 = tw 0 3 (mo 1 0 0 0) (mo 0 1 0 3) - tw 0 3 (mo 0 1 0 0) (mo 1 0 0 3) := by
  simp only [C0, tw, lt0, lt3, ← Finset.sum_sub_distrib, mo, pow_zero, pow_one, one_mul, mul_one]

/-- **The field `C0`.** -/
theorem curl9 (so : Sorted) : Curl9 := by
  refine ⟨fun x h hl hr hx => ?_, fun x h hr => ?_⟩
  · have : x ∈ (Submodule.span ℂ {C0}).comap (av ∘ₗ red.toLinearMap) := by
      have m := Submodule.mem_span_singleton_self (R := ℂ) C0
      refine table_lw so (by norm_num) h hr hl.lw ?_ ?_
      · rw [curl9_a]
        simp only [List.forall_mem_cons, two_nu, Submodule.mem_comap, LinearMap.comp_apply,
            AlgHom.toLinearMap_apply, red_tw, rd0, rd0', rd1, rd2, rd3, rd3']
        simp only [tw_zero₁, av_tw, rS_wl_mo, tw_smul₁, tw_smul₂]
        rw [C0_eq] at m ⊢
        refine ⟨?_, ?_, ?_, ?_, by simp⟩
        · convert Submodule.smul_mem _ (-(2 : ℂ)⁻¹) m using 1; norm_num; module
        · convert Submodule.smul_mem _ ((2 : ℂ)⁻¹) m using 1; norm_num; module
        · convert Submodule.zero_mem _ using 1; norm_num
        · rw [map_zero]; exact zero_mem _
      · rw [curl9_b]
        simp only [List.forall_mem_cons, three_nu, Submodule.mem_comap, LinearMap.comp_apply,
            AlgHom.toLinearMap_apply, red_th, rd0, rd0', rd1, rd2, rd3, rd3']
        simp [th_zero₁]
    rw [Submodule.mem_comap, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hx, av_inv hl] at this
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨c, hc.symm⟩
  · refine LinearMap.mem_ker.1 (table_rw so (by norm_num) h hr ?_ ?_)
    · rw [curl9_c]; simp only [List.forall_mem_cons, two_nu]; exact ⟨Qb_tw (.inr rfl) (.inr rfl) _ _, by simp⟩
    · rw [curl9_d]; simp

example : Sorted → Curl9 := curl9
end Recon.Free
#print axioms Recon.Free.curl9
