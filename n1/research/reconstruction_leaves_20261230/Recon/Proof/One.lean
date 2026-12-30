import Recon.Proof.TableSearch

/-!
# The node `One`: the type `(0,1)` occurs at most once up to dimension four
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free
open Tab

theorem one_a : L2 8 2 (· == 0) = [((0, 0, 1, 0, 0), 1, 1, 0, 0, 2), ((0, 1, 0, 0, 0), 1, 0, 1, 0, 2), ((0, 1, 1, 0, 1), 1, 0, 0, 0, 1),
    ((2, 1, 1, 0, 0), 3, 0, 0, 0, 2), ((3, 0, 0, 0, 2), 3, 0, 0, 1, 1)] := by decide +kernel
theorem one_b : L3 8 2 (· == 0) = [] := by decide +kernel

/-- **One field of the type `(0,1)`.** The average with the Weyl element leaves two fields, and the dotted rotation `up 1` moves one of them. -/
theorem one (so : Sorted) : One := by
  set y : Alg := tw 0 1 (mo 1 0 0 0) (mo 0 1 0 2) - tw 0 1 (mo 0 1 0 0) (mo 1 0 0 2) with hy
  set z : Alg := tw 3 3 (mo 0 0 0 2) (mo 0 0 1 1) with hz
  refine ⟨y, fun x h hl hr hu => ?_⟩
  have : x ∈ (Submodule.span ℂ {y, z}).comap av := by
    have m : y ∈ Submodule.span ℂ {y, z} := Submodule.subset_span (by simp)
    have m' : z ∈ Submodule.span ℂ {y, z} := Submodule.subset_span (by simp)
    refine table_lw so (by norm_num) h hr hl.lw ?_ ?_
    · rw [one_a]
      simp only [List.forall_mem_cons, two_nu, Submodule.mem_comap, av_tw, rS_wl_mo, tw_smul₁, tw_smul₂]
      refine ⟨?_, ?_, ?_, ?_, ?_, by simp⟩
      · convert Submodule.smul_mem _ (-(2 : ℂ)⁻¹) m using 1; rw [hy]; norm_num; module
      · convert Submodule.smul_mem _ ((2 : ℂ)⁻¹) m using 1; rw [hy]; norm_num; module
      · norm_num
      · norm_num
      · convert m' using 1; rw [hz]; norm_num; module
    · rw [one_b]; simp
  rw [Submodule.mem_comap, av_inv hl] at this
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 this
  have ry : rotA (1, Sl2.up 1) y = y := by
    rw [hy, map_sub, rotA_tw, rotA_tw]; simp only [rS_up_mo]; simp only [mo, pow_zero]
  have rz : rotA (1, Sl2.up 1) z = z - tw 3 3 (mo 0 0 0 2) (mo 0 0 0 2) := by
    rw [hz, rotA_tw, ← tw_sub₂, rS_up_mo, rS_up_mo]; congr 1; simp only [mo, pow_zero, one_smul]; ring
  have e := hu 1
  rw [map_add, map_smul, map_smul, ry, rz, smul_sub d, ← add_sub_assoc, sub_eq_self] at e
  have w : tw 3 3 (mo 0 0 0 2) (mo 0 0 0 2) ≠ 0 := fun e => by
    have b := (congrArg (T33 1 1) e).trans (map_zero _)
    rw [T33_tw] at b
    simp [mo] at b
  exact ⟨c, by rw [(smul_eq_zero.1 e).resolve_right w, zero_smul, add_zero]⟩

example : Sorted → One := one
end Recon.Free
#print axioms Recon.Free.one
