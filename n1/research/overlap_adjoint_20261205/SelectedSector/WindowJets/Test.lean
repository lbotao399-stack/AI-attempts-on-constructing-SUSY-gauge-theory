import WindowJets.Realize

/-! The Gaussian cap is derived. The event and the total incidence at each coordinate remain explicit tests on the physical ratio labels. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
open Matrix Filter Topology WickJets HeldChart ActualFiniteSU2OverlapU01
open scoped Matrix.Norms.Operator
variable {G I F X E : Type} [Fintype G] [Fintype I] [Fintype F] [Fintype X]
    [DecidableEq G] [DecidableEq I] [DecidableEq X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ} {u : E}
    {V : E → Rows G F} {W : Windows I G} {order : X × Fin 3 ≃ I}
    {links : E → X → SU2} {t y g R Kc : ℝ} {β : ℂ}

variable [HasContDiffBump E] (n : Native K u W V links t y g R Kc β)
    (order : X × Fin 3 ≃ I) (s : Finset X) (hb : 0 < β.re)

open KernelJets Guarded
variable {γ : Type} [Fintype γ] {chart : Set (I → ℝ)}
    (sel : Selection γ I K u) (old : Finset X) {ac : ℝ}


structure Test (order : X × Fin 3 ≃ I) (sel : Selection γ I K u) (old : Finset X)
    (Kc ac R : ℝ) (chart : Set (I → ℝ)) : Prop where
  pos : 0 < Kc
  tail : 0 ≤ ac
  tilt : 2*ac ≤ 1/(2*Kc)
  small : ∀ i, 16*(∑ j, count (sel.endpoints j) i*sel.x j) ≤ 1/(2*Kc)
  event : ∀ z ∈ chart, ∀ i ∈ old, large order.toEmbedding R z i

omit [Fintype X] [DecidableEq X] [Fintype I] [HasContDiffBump E] in
theorem Test.support {A : E → Matrix I I ℝ} (v : Test order sel old Kc ac R chart)
    (q : (Kc • (1 : Matrix I I ℝ) - β.re⁻¹ • A u).PosSemidef) :
    Support sel A β Kc ac R order.toEmbedding old chart :=
  ⟨v.pos,q,v.tail,v.tilt,v.small,v.event⟩

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Test
#print axioms XuGap.WindowJets.Test.support
