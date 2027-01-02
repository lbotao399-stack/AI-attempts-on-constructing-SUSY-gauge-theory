import WickJets.Projected
import WickJets.Whole

/-! Both endpoint sums for derivatives of the literal Gram formula at varying parameters. The price stays at the original Neumann bound even at order zero. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths
variable {Ω I Y : Type} [MeasurableSpace Ω]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D α β : ℝ}
variable {J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {W : Paths Ω α I J} {R : Paths Ω α J J}
    (T : Walks W K u D) (V : Walks R K u D)
    {q d : ℝ} (hq : 0 ≤ q) (lt : q < 1) (ht : R.both q)
    (ha : 0 ≤ α)
variable {P : E → Ω → Matrix I I ℂ} {A : E → Ω → Matrix J I ℂ} {B : E → Ω → Matrix I J ℂ}
    (hp : ∀ a z, P a z * P a z = P a z) (he : ∀ a z, A a z * P a z = A a z)
    (seed : ∀ a z, (T.evaluate a).read z = P a z * B a z)
    (right : ∀ a z, (V.evaluate a).read z = 1 - A a z * B a z)
    (left : ∀ a, Admits α (fun z => P a z - B a z * A a z) q)

include hq lt ht ha hp he seed right left in
theorem gram_derivatives (hd : 0 ≤ d) (hw : W.both d)
    {ε : ℝ} (hn : 0 ≤ D) (hε : 0 < ε) (gap : (K:ℝ)*ε ≤ α)
    (a : E) (z : Ω) (k : ℕ) (hk : k ≤ K) :
    let value := fun b => P b z * (A b z).conjTranspose * (A b z * (A b z).conjTranspose)⁻¹
    let cost := fun i j => ‖iteratedFDeriv ℝ k (fun b => value b i j) a‖
    (∀ i j, ContDiff ℝ K (fun b => value b i j)) ∧
    (∀ i, ∑ j, cost i j ≤ (D*(1+ε⁻¹))^k*(d/(1-q))) ∧
    (∀ j, ∑ i, cost i j ≤ (D*(1+ε⁻¹))^k*(d/(1-q))) := by
  intro value cost
  let Z := T.mul (V.remainder hq lt ht 0)
  have eq : value = fun b => (Z.evaluate b).read z :=
    funext fun b => (gram_read T V hq lt ht ha hp he seed right left b z).symm
  unfold cost
  rw [eq]
  exact ⟨fun i j => (Z.endpoint a hn hε gap i j z).1,
    Z.two_ends a hn hε gap (solve_price hq lt ht hd hw) z k hk⟩

end
end XuGap.WickJets
#print axioms XuGap.WickJets.gram_derivatives
