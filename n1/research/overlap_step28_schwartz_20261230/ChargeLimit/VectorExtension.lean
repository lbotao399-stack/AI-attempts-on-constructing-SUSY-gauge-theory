import ChargeLimit.MomentKernel

/-! The vector-valued extension on the Euclidean direct sum.
This is used both for vacuum amplitudes and for the commutative
algebra of compressed word operators. -/
noncomputable section
open Paper SchwartzKernel
open scoped SchwartzMap
namespace ChargeLimit.Ordered.Separate
open Tubes
theorem bundle {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {k : ℕ} {G : (Fin k → Test) → H} (h : Separate G) :
    ∃ B : 𝓢(Bundle k,ℂ) →L[ℂ] H, ∀ (f : Fin k → Test) (q : 𝓢(Bundle k,ℂ)),
      (∀ x, q x = ∏ j, f j (x j)) → B q = G f := by
  obtain ⟨C,n,hC,hn⟩ := h.estimate
  obtain ⟨A,hA⟩ := exists_kernel h.multi C hC n hn
  let R : 𝓢(Bundle k,ℂ) →L[ℂ] 𝓢(Points k,ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ee X k).symm
  exact ⟨A.comp R,fun f q hq => hA f (R q) (fun x => hq ((ee X k).symm x))⟩

end ChargeLimit.Ordered.Separate
