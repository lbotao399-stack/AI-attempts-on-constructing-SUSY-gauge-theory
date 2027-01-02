import YM.CF.Gully.Tax
/-! Candidate direct linear auxiliary motor for arbitrary even Ewe.
No nonlinear mass-dependent tag log; uncompiled against native source. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 24000
noncomputable section
namespace YM.CF.Gully
open Function Fock Filter Metric NormedSpace Lat Lattice Branch Cube Tenant MeasureTheory Phase Finset Mir Scroll Spire RP Str Petal Manifest Palot Stilo Dial Paige Vault Brace RG Push.AbsoluteSums Trees
open scoped Topology Classical BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator
open Maize Gloss Floe Ave Phase.Sample Jet Pastry Drapes Gas
attribute [local instance] opCStarAlgebra
variable {m B:Side}{e U H C D w:ℝ}{n:ℕ}{S:Stamp m B}{p:1≤H}
variable {Q:Train m B e→Ewe m B}

/-- The actual dedicated linear ticket, not the mass-dependent exponent.
All original Manifest support, actual seat and cue law are preserved. -/
theorem motorFullCoInk
    (h:Dedicated p S Q w)
    (hg:w≠0→Grove (terr _) S)
    (hU:1≤U) (hC:0≤C) (hD:0≤D)
    (hJet:shines e U n Q H (C*w))
    (hFire:∀ (E:Type)[NormedAddCommGroup E][NormedSpace ℝ E]
        [FiniteDimensional ℝ E](V:Set E),IsOpen V→
      ∀ (f:E→Briar m B e), (∀ x∈V,TransK n (fun i=>(f i).val) x U)→
      FireK V (rock m B ∘ (fun i=>(f i).val)) D n) :
    CoInk (pavilion m B S) e H p U n (motor (Ave.travel m B e H p) Q)
      (w+mercury (chairs m B S).card n D (C*w)) := by
  let T:=Ave.travel m B e H p
  let a:=mercury (chairs m B S).card n D (C*w)
  have ha:0≤a:=(mul_nonneg hC h.price).trans (bigger n _ (mul_nonneg hC h.price) hD)
  refine ⟨{h.flush with price:=add_nonneg h.price ha,
    shape:=fun z=>pad_grove (m:=m) (B:=B) (hg (fun hw=>z (by simp [a,hw,mercury]))),
    owns:=fun x=>(h.flush.owns x).trans (le_add_of_nonneg_right ha)},?_⟩
  intro E _ _ _ f V o t x hx
  let p' := T.seat ∘ f
  have hp:FireK V p' D n:=hFire E V o f t
  let L:Ewe m B→L[ℝ] Ewe m B := (dilF H).toLinearMap.toContinuousLinearMap
  have hq := waitB hp (fun i z=>dilF H (Q (f i,z))) (chairs m B S)
    (fun i _=>h.records (f i)) (fun z i hi hz=>?_)
    (mul_nonneg hC h.price)
    (fun i _ z z' g g' a=>congrArg (dilF H) (h.localise _ _ _ a g g'))
    (fun i _=>?_ ) x hx
  · have hswap (i:E) :
        dilF H (motor T Q (f i)) =
          ∫ z, fall (p' i) z • dilF H (Q (f i,z)) ∂rains m := by
      unfold motor
      rw [show dilF H (∫ z,bet (T.seat (f i)) (fun z=>Q (f i,z)) z ∂rains m) =
          L (∫ z,bet (T.seat (f i)) (fun z=>Q (f i,z)) z ∂rains m) from rfl,
        ← L.integral_comp_comm (net_compact (h.cashG (f i)))]
      apply integral_congr_ae
      exact Eventually.of_forall fun z=>by simp [bet,L,p',Function.comp_apply,map_smul]
    simp_rw [hswap]
    exact hq.mono (le_add_of_nonneg_left h.price)
  · let W := {j:E | j∈V ∧ fall (p' j) z≠0}
    have hWo:IsOpen W:=by
      rw [isOpen_iff_mem_nhds]
      intro j hj
      filter_upwards [o.mem_nhds hj.1,
        (fire_num hp hj.1 _ z).continuousAt.eventually_ne hj.2] with l hl hk
      exact ⟨hl,hk⟩
    exact hJet E (fun j=>(f j,z)) W hWo (fun j hj=>hj.2)
      (fun j hj=>⟨pays (m:=m) (B:=B) hj.2,t j hj.1,voteR z hU j⟩)
      i ⟨hi,hz⟩
  · have hc:=L.continuous.comp (h.cashG (f i))
    convert hc using 1
    funext z
    simp [L,bet,p',Function.comp_apply,map_smul]

/- The final source bank uses the actual existing groupT with R=pavilion
m B, and the same stash / cellHit rent absorption as Gully/Tax.coin_s.
The exact same motor equality is proven coefficientwise by rain_law
on the actual constant-pairing skin; this leaf only implements the
genuine local linear jet/Token receiver. -/
end YM.CF.Gully
