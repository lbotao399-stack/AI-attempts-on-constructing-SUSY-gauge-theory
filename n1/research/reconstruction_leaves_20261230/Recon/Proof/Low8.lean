import Recon.Proof.TableSearch

/-!
# The node `Low8`: no field of dotted weight three in the cohomology up to weight eight, and none of weight four up to weight seven
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free
open Tab

theorem low8_a : L2 8 3 (fun _ => true) =
    [((1, 0, 0, 0, 1), 1, 0, 1, 0, 2), ((1, 0, 0, 0, 1), 1, 1, 0, 0, 2), ((1, 0, 0, 0, 1), 3, 0, 0, 0, 2)] := by decide +kernel
theorem low8_b : L3 8 3 (fun _ => true) = [] := by decide +kernel
theorem low8_c : L2 7 4 (fun _ => true) = [] := by decide +kernel
theorem low8_d : L3 7 4 (fun _ => true) = [] := by decide +kernel

/-- **No field for `low`.** -/
theorem low8 (so : Sorted) : Low8 := by
  refine ⟨fun x h hr hx => ?_, fun x h hr => ?_⟩
  · have : x ∈ (⊥ : Submodule ℂ Alg).comap red.toLinearMap := by
      refine table_rw so (by norm_num) h hr ?_ ?_
      · rw [low8_a]
        simp only [List.forall_mem_cons, two_nu, Submodule.mem_comap, AlgHom.toLinearMap_apply, red_tw, rd0, rd0', rd1, rd2, rd3, rd3']
        simp [tw_zero₁]
      · rw [low8_b]; simp
    rw [← hx]; exact (Submodule.mem_bot ℂ).1 this
  · refine (Submodule.mem_bot ℂ).1 (table_rw so (by norm_num) h hr ?_ ?_)
    · rw [low8_c]; simp
    · rw [low8_d]; simp

example : Sorted → Low8 := low8
end Recon.Free
#print axioms Recon.Free.low8
