import Guarded.Weight

/-! Use the joint signed Wick price, removing the retained chain reserve from the available pointwise cost and restoring it in the site test. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths ConnectedGas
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
    (assignment : assigned A C k U X Z a D)
    (o : Index) (H j b : ℕ) (z : Site m)
    (pp : 0 ≤ δ) (fits : 2*(δ+1)*(tileCount H:ℝ) ≤ L)
    (pos : 0 < b) (ma : a ≤ 2*b) (hη : 0 ≤ η)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (X (key i j)) ∈ old i)
variable (ha : 0 ≤ α) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (op : A.cap (s/R^3)) (p : C.cap (B*R^2)) (sq : squareRows C.price q)


variable (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c : Ω → I → ℂ) (hc : ∀ z i, ‖c z i‖ ≤ w i)

def fee (D : letter A C k → chains (L*m))
    (t : orders (PhysicalKeys.roster A C k key s q h)) :=
  ConnectedGas.price (net A C k key D w) t.2 / hold A C k key t.2

include hw in
omit [Fintype Y] [LinearOrder Y] in
theorem fee_nn (hs : 0 ≤ s) (hh : 0 ≤ h) (D : letter A C k → chains (L*m))
    (t : orders (PhysicalKeys.roster A C k key s q h)) : 0 ≤ fee A C k key w D t :=
  div_nonneg (price_nn _ (net_nonneg A C k key D w hw hs hh) _) (hold_pos _ _ _ _ _).le

include assignment ha pr cap hs op sq hw hc in
theorem fee_outputs (t : orders (PhysicalKeys.roster A C k key (s/R^3) q h)) (x : Ω) :
    ∑ y, ‖ordered A C k key c t.2 x y‖ ≤ fee A C k key w D t := by
  have e := ordered_price A C k key D assignment ha ((pow_pos pr 3).trans_le cap)
    (div_nonneg hs (pow_nonneg pr.le 3)) op sq c w hw t.2 (fun _ => x) (fun _ => hc x)
  rw [fee,le_div_iff₀ (hold_pos _ _ _ _ _),mul_comm,Finset.mul_sum]
  exact e

omit [Fintype Y] [LinearOrder Y] in
theorem restore_fee (d₀ : ℕ) (t : orders (PhysicalKeys.roster A C k key s q h)) :
    let E := enlarged A C k key old o H b a X D
    testWeight A C k key old o H j b a z δ d₀ X D t *
      Real.exp (coverNumber b (carrier E t.2)) * fee A C k key w D t =
      wholePrice E z b (net A C k key D w) (size A C k key old a D) j (δ+1) d₀ t := by
  classical
  simp only [testWeight,wholePrice,test,fee]
  split
  · rw [mul_right_comm _ (hold _ _ _ _ _),article_step,mul_assoc,mul_div_cancel₀ _ (hold_pos _ _ _ _ _).ne']
  · rw [zero_mul,zero_mul,mul_zero]

end
end XuGap.Guarded
#print axioms XuGap.Guarded.fee
#print axioms XuGap.Guarded.fee_nn
#print axioms XuGap.Guarded.fee_outputs
#print axioms XuGap.Guarded.restore_fee
