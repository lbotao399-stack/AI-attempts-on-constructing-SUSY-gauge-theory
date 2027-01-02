import ConnectedGas.Exponential
import ConnectedGas.Decorated

/-! Apply the connected tail estimate directly to the global signed Wick coefficient at each connected decorated word. No scalar product of separately contracted words appears. -/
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

open Classical in
def tested (a : ℕ) (z : Site m) (δ : ℝ) (n : ℕ)
    (X : Fin N → ActualFiniteSU2OverlapU01.Site (L*m)) (D : letter A C k → chains (L*m))
    (t : orders (PhysicalKeys.roster A C k key s q h)) (x : Finset Y → Ω) :=
  let E := enlarged A C k key old o H b a X D
  if n ≤ t.1 ∧ connected E z t.2 then
    article b j δ (carrier E t.2) (∑ i, size A C k key old a D (t.2 i)) *
      allOutputs A C k key c t.2 x
  else 0

theorem tested_nn (n : ℕ) (X : Fin N → ActualFiniteSU2OverlapU01.Site (L*m))
    (D : letter A C k → chains (L*m))
    (t : orders (PhysicalKeys.roster A C k key s q h)) (x : Finset Y → Ω) :
    0 ≤ tested A C k key old o H j b c a z δ n X D t x := by
  simp only [tested]
  split
  · exact mul_nonneg (article_nn _ _ _ _ _) (allOutputs_nn _ _ _ _ _ _ _)
  · exact le_rfl

include g ha pr cap hs op sq hw in
theorem tested_le (n : ℕ)
    (t : orders (PhysicalKeys.roster A C k key (s/R^3) q h)) (x : Finset Y → Ω)
    (hc : ∀ y i, ‖c (x y) i‖ ≤ w i) :
    tested A C k key old o H j b c a z δ n X D t x ≤
      wholePrice (enlarged A C k key old o H b a X D) z b (net A C k key D w)
        (size A C k key old a D) j δ n t := by
  classical
  simp only [tested,wholePrice,test]
  split
  next =>
    exact mul_le_mul_of_nonneg_left
      (ordered_price A C k key D g ha ((pow_pos pr 3).trans_le cap)
        (div_nonneg hs (pow_nonneg pr.le 3)) op sq c w hw t.2 x hc)
      (article_nn _ _ _ _ _)
  next => rw [mul_zero]

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.tested
#print axioms XuGap.ConnectedGas.tested_nn
#print axioms XuGap.ConnectedGas.tested_le
