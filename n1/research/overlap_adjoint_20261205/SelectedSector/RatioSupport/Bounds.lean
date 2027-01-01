import RatioSupport.Physical

/-! The original exponent, its coefficient price and the common pointwise envelope share the same projected site support. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 Step17Source.Occupied.Marked
open ActualPhysicalWindowResidual851 Matrix
open WindowJets (discrepancy)
open PhysicalWindows (Coordinate cell)
variable {m : ℕ} [NeZero m] {H r : ℕ} {G I : Type} [Fintype G] [DecidableEq G]
  {A : Matrix G G ℝ} {O : NativeWindowRoster G} {j : G → ℝ} {σ α D c M B T g g₀ t : ℝ}
  {β : ℂ} (π : G → Site m) (loc : I ↪ G)

def Estimate (π : G → Site m) (H r : ℕ) (A : Matrix G G ℝ) (O : NativeWindowRoster G)
    (j : G → ℝ) (β : ℂ) (g : ℝ) (loc : I ↪ G) (α σ D c M B T : ℝ) : Prop :=
  let p := uniform π loc σ r D c M B T
  let x := ratioPrice A O j β g loc
  (∀ q, x q ≤ p q ∧ ∀ z, ‖ratioExponent A O j β g loc z q‖ ≤
    p q ^ 2 * (1 + ((ratioEndpoints q).map (fun i => (z i)^2)).sum)) ∧
  ∀ y, let f := hit π H r loc y α
       Summable (f x) ∧ Summable (f p) ∧ (∑' q, f x q) ≤ (∑' q, f p q) ∧
         (∑' q, f p q) ≤ Real.exp (-(σ/200)*r)

theorem estimate (hc : 0 < c) (h0 : 0 < g₀) (hg : c*g₀ ≤ g)
    (hβ : ‖β*(g:ℂ)^2‖ ≤ D) (hs : g₀⁻¹ * Real.exp (-(σ/50)*r) ≤ 1)
    (ht : 0 ≤ t) (lt : t ≤ 1) (hT : 0 ≤ T)
    (v : RatioWords.Entries A O j (separation π) σ M (M*discrepancy σ (r/25) M B)
      (t*(M*discrepancy σ (r/25) M B*T)))
    (w : ∀ y, let f := hit π H r loc y α (uniform π loc σ r D c M B T)
              Summable f ∧ (∑' q, f q) ≤ Real.exp (-(σ/200)*r)) :
    Estimate π H r A O j β g loc α σ D c M B T := by
  have h := dominates π loc hc h0 hg hβ hs ht lt hT v
  refine ⟨fun q => ⟨h q,pointwise π loc hc h0 hg hβ hs ht lt hT v q⟩,fun y => ?_⟩
  have b := reduce π loc _ (fun _ => Real.sqrt_nonneg _) h (w y).1
  exact ⟨b.1,(w y).1,b.2,(w y).2⟩

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.Estimate
#print axioms XuGap.RatioSupport.estimate
