import PaperStep13ScalarAssembly

/-! One real fitted trajectory for one actual prepared source,
then preservation of every literal raw word with the same normalized
vacuum. The actual analytic source inputs and admitted trace
identities remain the physical supplier. -/
noncomputable section
open Set
namespace Paper.Step13ScalarAssembly
open Paper.Step13TraceCore

theorem actual_fitted_normalized_history {k:ℕ} (P:ActualFit k)
    {W:Type} (A:ActualRead P.returnMap W)
    (hadmit:∀ b∈box P.c P.R,A.admitted b)
    (δ:ℂ) (hδ:‖δ‖≤P.r 0/8) (hreal:star δ=δ) :
    ∃ b,b∈box P.c P.R ∧ (∀ s,(b s).im=0 ∧ 0<(b s).re) ∧
      b 0=P.x+δ ∧ (∀ j:Fin k,(P.returnMap.step j (b j.succ)
         (arrays P.returnMap b j.succ)).1=b j.castSucc) ∧
      ∀ (F vacuum:W) (s:Fin (k+1)),
        A.raw (b (Fin.last k)) F / A.raw (b (Fin.last k)) vacuum =
          A.read s (b s) (arrays P.returnMap b s) F /
            A.read s (b s) (arrays P.returnMap b s) vacuum := by
  obtain ⟨b,hb,hfit,hpos,h0,hmatch⟩:=actual_consecutive_real_fit P δ hδ hreal
  exact ⟨b,hb,hpos,h0,hmatch,fun F vacuum s=>
    actual_normalized_history P.returnMap A P.x P.m δ b hfit
      (fun j=>(hpos j).1) (hadmit b hb) F vacuum s⟩

end Paper.Step13ScalarAssembly
#print axioms Paper.Step13ScalarAssembly.actual_fitted_normalized_history
