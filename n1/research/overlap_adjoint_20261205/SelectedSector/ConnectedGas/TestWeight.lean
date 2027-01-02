import ConnectedGas.AllOrders

/-! The connected hit, union price and residual charge are field-independent. Keep them outside the absolute value in the selected integral. -/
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

variable (small : (2*(b:ℝ)+1)^4 * hitCost L b H j (δ+1) η ≤ 1)
variable (c : Ω → I → ℂ)


open Classical in
def testWeight (a : ℕ) (z : Site m) (δ : ℝ) (n : ℕ)
    (X : Fin N → ActualFiniteSU2OverlapU01.Site (L*m)) (D : letter A C k → chains (L*m))
    (t : orders (PhysicalKeys.roster A C k key s q h)) :=
  let E := enlarged A C k key old o H b a X D
  if n ≤ t.1 ∧ connected E z t.2 then
    article b j δ (carrier E t.2) (∑ i, size A C k key old a D (t.2 i)) *
      hold A C k key t.2
  else 0

omit [Fintype Y] [LinearOrder Y] in
theorem testWeight_nn (n : ℕ) (X : Fin N → ActualFiniteSU2OverlapU01.Site (L*m))
    (D : letter A C k → chains (L*m))
    (t : orders (PhysicalKeys.roster A C k key s q h)) :
    0 ≤ testWeight A C k key old o H j b a z δ n X D t := by
  simp only [testWeight]
  split
  · exact mul_nonneg (article_nn _ _ _ _ _) (hold_pos A C k key t.2).le
  · exact le_rfl

include g pp large pos ma hη base occ ha pr cap hs hb cut op p sq small in
theorem finite_hits
    (budget : anchorPay root old c a (widthCost s q 1 B/R^3) η d) (n : ℕ) (x : Ω)
    (v : Finset (orders (PhysicalKeys.roster A C k key (s/R^3) q h))) :
    let r := hitCost L b H j (δ+1) η
    (∑ t ∈ v, ∑ y, testWeight A C k key old o H j b a z δ n X D t *
      ‖ordered A C k key c t.2 x y‖) ≤ r * ((2*(b:ℝ)+1)^4 * r)^n := by
  intro r
  have e := common_field A C k key root old g o H j b z pp large pos ma hη base occ
    ha pr cap hs hb cut op p sq small c budget n x
  refine le_trans ?_ ((e.1.sum_le_tsum v (fun t _ =>
    tested_nn A C k key old o H j b z c n X D t (fun _ => x))).trans e.2)
  refine Finset.sum_le_sum fun t _ => ?_
  simp only [testWeight,tested]
  split
  · rw [allOutputs,Finset.mul_sum]
    simp only [mul_assoc,le_refl]
  · simp

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.testWeight
#print axioms XuGap.ConnectedGas.testWeight_nn
#print axioms XuGap.ConnectedGas.finite_hits
