import ActualAuthorPreparedRootBank432
import Paper.Step12

/-! Same selected author history: actual prepared assignment root
bank, original normalized physical block identity, and both signed
one-loop running parts. No change of law or score claim. -/
noncomputable section
namespace Paper
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale
  YM.CF.Scree YM.CF.Skye YM.CF.Fock YM.Tree Filter Finset
open scoped Topology BigOperators

/-- For each allowed prescribed coupling choose the actual running
window constants and the common lower physical period before M,k.
Then choose a single genuine Prepared history, keep its exact
positive regular/forced root bank, and apply the literal density
and running identities to that same history. -/
theorem actualPreparedRootBankAndRunning432 (P : Setting) :
    ∃ (x₀ : ℝ) (E : Set ℝ), E.Countable ∧ P.genesis ≤ x₀ ∧
      ∀ x (hx : P.genesis ≤ x), x₀ ≤ x → x ∉ E →
      let Q := P.withCoupling x hx
      ∃ (C : ℝ) (e : ℕ → ℝ) (m₀ : ℕ), Tendsto e atTop (𝓝 0) ∧
        ∀ M : ℕ+, m₀ ≤ M → ∀ k,
          ∃ H : History Q (M*P.M) k,
            H.steps.Prepared Q.P Q.delay ∧
            Nonempty (ActualHistoryAssignmentRootBank432 H) ∧
            H.inverseCoupling 0 = Q.x/4 ∧
            (∀ V τ, H.effective k (V,τ) =
              bareDensity Q (4*H.inverseCoupling k) (H.radius k) V) ∧
            (∀ j<k, ∃ w : Haro.SpaceM, ‖w‖ ≤ Q.R0 (Q.expected j) ∧
              ∀ᵐ V ∂city (H.side j), H.effective j V =
                H.blockStep j (4*H.inverseCoupling (j+1)) w (H.effective (j+1)) V) ∧
            (∀ j≤k, H.partition j (H.couplings j) = H.partition k (H.couplings k)) ∧
            ∀ (j n : ℕ), j+n ≤ k →
              |∑ i ∈ range n, H.gaugeChange (j+i)-22/3/(8*Real.pi^2)*(n*Real.log Q.ratio)| ≤ C ∧
              |∑ i ∈ range n, H.gluinoChange (j+i)+4/3/(8*Real.pi^2)*(n*Real.log Q.ratio)| ≤ C ∧
              |H.inverseCoupling (j+n)-H.inverseCoupling j-
                (∑ i ∈ range n,H.gaugeChange (j+i)+∑ i ∈ range n,H.gluinoChange (j+i))| ≤
                  ∑ i ∈ range n,e (j+i) ∧
              |H.inverseCoupling (j+n)-H.inverseCoupling j-
                6/(8*Real.pi^2)*(n*Real.log Q.ratio)| ≤ 2*C+∑ i ∈ range n,e (j+i) := by
  obtain ⟨x₀,E,hE,h₀,hex⟩ := actualPreparedRootBankExists432 P
  refine ⟨x₀,E,hE,h₀,fun x hx h₁ h₂ => ?_⟩
  let Q := P.withCoupling x hx
  obtain ⟨C,e,he,hr⟩ := step12 Q
  obtain ⟨m₀,hM⟩ := hex x hx h₁ h₂
  refine ⟨C,e,m₀,he,fun M hm k => ?_⟩
  obtain ⟨H,hPrep,hRoot⟩ := hM M hm k
  exact ⟨H,hPrep,hRoot,H.prescribed,
    (fun V τ=>H.bare V τ),
    (fun j hj=>H.step j hj),
    (fun j hj=>H.total j hj),
    (fun j n hj=>hr (M*P.M) k H j n hj)⟩

end Paper
#print axioms Paper.actualPreparedRootBankAndRunning432
