import WindowJets.Native

/-! Realize the copies, marginal law, real cap and all nearby matrix tests on one common extension of the original affine rows. -/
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


def Native.entryRate := K*(n.D+n.D)+1

def Native.allowance := charge y (1+n.N*n.H)
  (budget K n.ρ n.m (1+n.N*n.H) (1+n.N*n.H) n.Q)

def Native.meanRate := (K*(n.D+n.D)+(n.D+n.D)+1) *
  (budget K n.ρ n.m (1+n.N*n.H) (1+n.N*n.H) n.Q*(n.N*n.T)+1)

omit [DecidableEq X] in
include n hb in
theorem Native.realize :
    let D := n.entryRate
    let B := n.allowance
    ∃ V' : E → Rows G F,
      V' =ᶠ[𝓝 u] V ∧ 0 ≤ n.meanRate ∧
      (∀ᶠ w in 𝓝 u, ∀ i ∈ s, speed K w t n.meanRate (fun x => offsets W V' order x i)) ∧
      (∀ w, (y • W.cov (V' w)).PosDef) ∧
      (Kc • (1 : Matrix I I ℝ) - β.re⁻¹ • (y • W.cov (V' u))).PosSemidef ∧
      0 ≤ D ∧ 0 ≤ B ∧ ∀ᶠ w in 𝓝 u,
        (∀ i j, priced K w D B (fun x => (y • W.cov (V' x)) i j)) ∧
        (∀ i j, ‖(y • W.cov (V' w))⁻¹ i j‖ ≤ B) := by
  obtain ⟨V',eq,p,pg,pc⟩ := WindowJets.safe W n.O n.same n.prices n.rows n.metric
    n.exponential n.gap n.strict n.lower n.locality n.margin
  have lo := n.lower
  rw [← eq.eq_of_nhds] at lo
  have b := supply W n.O n.same n.prices p n.metric n.exponential n.gap n.strict lo
    n.locality n.margin pg n.comparison
  have a := cap W n.O n.same n.prices p n.metric n.exponential n.gap n.strict lo
    n.locality n.margin pg n.comparison hb n.width
  have v := copies W n.O n.same n.prices p n.metric n.exponential n.gap n.strict lo
    n.locality pg order s n.small
  have d := p.hd
  exact ⟨V',eq,v.1,v.2,fun w => (pc w).smul n.comparison,a,by unfold Native.entryRate; positivity,b⟩

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Native.entryRate
#print axioms XuGap.WindowJets.Native.allowance
#print axioms XuGap.WindowJets.Native.meanRate
#print axioms XuGap.WindowJets.Native.realize
