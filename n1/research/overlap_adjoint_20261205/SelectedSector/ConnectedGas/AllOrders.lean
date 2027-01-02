import ConnectedGas.Signed

/-! Uniform connected sum of the signed, factorially weighted physical readings. A constant field selection only needs pointwise input budgets. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths
open GroupedPaths OccupiedCover PhysicalKeys
variable {Ω Y I : Type} {N : ℕ} {α s q B R h η : ℝ} {d : I → ℕ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : ∀ i, Fin (d i) ↪ Fin N)

open ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {a L m : ℕ} [NeZero m] [NeZero L] (root : I → Site (L*m)) (old : I → Finset (Site (L*m)))
    {U : Ω → ActualFiniteSU2OverlapU01.Config (L*m)}
    {X : Fin N → ActualFiniteSU2OverlapU01.Site (L*m)}
    {Z : Y → ActualFiniteSU2OverlapU01.Site (L*m)} {D : letter A C k → chains (L*m)}

variable [Fintype Y] [LinearOrder Y] {δ : ℝ}
    (g : assigned A C k U X Z a D)
    (o : Index) (H j b : ℕ) (z : Site m)
    (pp : 0 ≤ δ) (large : 2*(δ+1)*(tileCount H:ℝ) ≤ L)
    (pos : 0 < b) (ma : a ≤ 2*b) (hη : 0 ≤ η)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (X (key i j)) ∈ old i)
variable (ha : 0 ≤ α) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (op : A.cap (s/R^3)) (p : C.cap (B*R^2)) (sq : squareRows C.price q)


variable (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pay : ∀ u (v : Finset I), (∀ i ∈ v, root i = u) →
      ∑ i ∈ v, Real.exp (coverNumber a (old i)) * w i * (widthCost s q 1 B/R^3)^(d i) ≤ η)
    (small : (2*(b:ℝ)+1)^4 * hitCost L b H j (δ+1) η ≤ 1)

variable (c : Ω → I → ℂ)

include g pp large pos ma hη base occ ha pr cap hs hb cut op p sq hw pay small in
theorem all_orders (n : ℕ)
    (x : orders (PhysicalKeys.roster A C k key (s/R^3) q h) → Finset Y → Ω)
    (hc : ∀ t y i, ‖c (x t y) i‖ ≤ w i) :
    let f := fun t => tested A C k key old o H j b c a z δ n X D t (x t)
    let r := hitCost L b H j (δ+1) η
    Summable f ∧ (∑' t, f t) ≤ r * ((2*(b:ℝ)+1)^4 * r)^n := by
  intro f r
  have sm := decorated_tail A C k key root old g o H j b z pp large pos ma hη base occ ha
    pr cap hs hb cut op p w hw pay small n
  have nn (t) : 0 ≤ f t := tested_nn A C k key old o H j b z c n X D t (x t)
  have bd := fun t => tested_le A C k key old g o H j b z ha pr cap hs op sq w hw c
    (δ := δ) n t (x t) (hc t)
  have hsum := Summable.of_nonneg_of_le nn bd sm.1
  exact ⟨hsum,(hsum.tsum_le_tsum bd sm.1).trans sm.2⟩

include g pp large pos ma hη base occ ha pr cap hs hb cut op p sq small in
theorem common_field
    (budget : anchorPay root old c a (widthCost s q 1 B/R^3) η d) (n : ℕ) (x : Ω) :
    let f := fun t : orders (PhysicalKeys.roster A C k key (s/R^3) q h) =>
      tested A C k key old o H j b c a z δ n X D t (fun _ => x)
    let r := hitCost L b H j (δ+1) η
    Summable f ∧ (∑' t, f t) ≤ r * ((2*(b:ℝ)+1)^4 * r)^n :=
  all_orders A C k key root old g o H j b z pp large pos ma hη base occ ha pr cap hs hb cut op p sq
    (fun i => ‖c x i‖) (fun _ => norm_nonneg _) (budget x) small c n
    (fun _ _ => x) (fun _ _ _ => le_rfl)

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.all_orders
#print axioms XuGap.ConnectedGas.common_field
