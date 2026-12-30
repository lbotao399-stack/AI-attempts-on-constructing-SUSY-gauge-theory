import Recon.Proof.TableSearch

/-!
# The node `Chi`: `tr λ̄₊F̄₊₊` is the only field of its dimension and dotted weight, and `Q̄⁰_+` does not annihilate it
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free
open Tab

theorem chi_a : L2 7 3 (fun _ => true) = [((1, 0, 0, 0, 1), 3, 0, 0, 0, 2)] := by decide +kernel
theorem chi_b : L3 7 3 (fun _ => true) = [] := by decide +kernel
theorem chi_eq : chi = two (ty 1 0 0 0 1) (ty 3 0 0 0 2) := by
  rw [two_ty, show mo 0 0 0 1 = μb 1 by simp [mo], show mo 0 0 0 2 = μb 1 ^ 2 by simp [mo]]; rfl
theorem chi_live : Qb 1 chi ≠ 0 := fun e => by
  have a : Qb 1 chi = tw 3 3 (μb 1 * μb 1) (μb 1 ^ 2) := by
    simp only [chi, map_sum, Qb_mul, Qb_lamb, Qb_Fbar, mul_zero, zero_add]; rfl
  have b := (congrArg (T33 1 1) (a.symm.trans e)).trans (map_zero _)
  rw [T33_tw] at b
  simp at b

/-- **The field `chi`.** -/
theorem chi' (so : Sorted) : Chi where
  ne e := chi_live (by rw [e, map_zero])
  left A := by rw [chi_eq, two_ty, rotA_tw]; simp only [mo, map_mul, map_pow, rS_μb_left, pow_zero, map_one]
  right := by rw [chi_eq]; exact rw_two _ _
  high t := by rw [chi_eq, two_ty, rotA_tw, rS_up_mo, rS_up_mo]; simp only [mo, pow_zero]
  live := chi_live
  only x h hr := by
    have : x ∈ Submodule.span ℂ {chi} := by
      refine table_rw so (by norm_num) h hr ?_ ?_
      · rw [chi_a, chi_eq]; simpa using Submodule.mem_span_singleton_self _
      · rw [chi_b]; simp
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨c, hc.symm⟩

example : Sorted → Chi := chi'
end Recon.Free
#print axioms Recon.Free.chi'
