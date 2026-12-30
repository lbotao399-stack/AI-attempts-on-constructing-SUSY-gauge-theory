import Recon.Proof.Attach
import SchwartzKernel.Compact

/-! # Proof of `ProductFunction`: one point at a time, with the product of `Attach`. -/

noncomputable section

open scoped ContDiff SchwartzMap
open GoT GoT.Theory SchwartzKernel

namespace Recon

open Proof

theorem productFunction : ProductFunction := fun m => by
  induction m with
  | zero => exact fun f => ⟨ofCompact (fun _ => 1) contDiff_const (HasCompactSupport.of_compactSpace _), fun x => by simp [ofCompact_apply]⟩
  | succ m ih =>
    intro f
    obtain ⟨P, hP⟩ := ih fun j => f j.succ
    let L : (Fin (m + 1) → E4) →L[ℝ] E4 × (Fin m → E4) := (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.pi fun j => .proj j.succ)
    obtain ⟨A, hA⟩ := exists_tensor_comp (f 0) L fun y hy => funext fun j =>
      Fin.cases (congrArg Prod.fst hy) (fun j => congrFun (congrArg Prod.snd hy) j) j
    exact ⟨A P, fun x => by rw [hA, hP, Fin.prod_univ_succ]; rfl⟩

example : ProductFunction := productFunction

end Recon
