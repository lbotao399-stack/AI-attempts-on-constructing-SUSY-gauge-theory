import ConnectedGas.Complete
import PhysicalKeys.Hit

/-! Use the carrier of each independently decorated physical input, with its assigned walks and complete halo. The input is a site budget before any connected selection. -/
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
    (op : A.cap (s/R^3)) (p : C.cap (B*R^2))


def enlarged (o : Index) (H b a : ℕ)
    (X : Fin N → ActualFiniteSU2OverlapU01.Site (L*m)) (D : letter A C k → chains (L*m))
    (t : PhysicalKeys.roster A C k key s q h) :=
  extended o H (fun t => old t.1) (fun t => X ∘ key t.1) (paths A C k key D) b a t

def size (a : ℕ) (D : letter A C k → chains (L*m))
    (t : PhysicalKeys.roster A C k key s q h) :=
  span (fun t => old t.1) (paths A C k key D) a t

variable (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pay : ∀ u (v : Finset I), (∀ i ∈ v, root i = u) →
      ∑ i ∈ v, Real.exp (coverNumber a (old i)) * w i * (widthCost s q 1 B/R^3)^(d i) ≤ η)
    (small : (2*(b:ℝ)+1)^4 * hitCost L b H j (δ+1) η ≤ 1)

include g pp large pos ma hη base occ ha pr cap hs hb cut op p hw pay small in
theorem decorated_tail (n : ℕ) :
    let P := net A C k key (s := s/R^3) (q := q) (h := h) D w
    let V := wholePrice (enlarged A C k key old o H b a X D) z b P
      (size A C k key old a D) j δ n
    let c := hitCost L b H j (δ+1) η
    Summable V ∧ (∑' t, V t) ≤ c * ((2*(b:ℝ)+1)^4 * c)^n := by
  intro P V c
  have nn := net_nonneg A C k key D w hw (div_nonneg hs (pow_nonneg pr.le 3))
    ((pow_pos pr 3).trans_le cap).le (q := q)
  refine complete_tail (enlarged A C k key old o H b a X D) z b P nn
    (size A C k key old a D) j pp ?_ small n
  intro y v _
  exact vertex_hit A C k key root old g o H j b y (by positivity : 0 ≤ δ+1) large pos ma hη
    base occ ha pr cap hs hb cut op p w hw pay v

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.enlarged
#print axioms XuGap.ConnectedGas.size
#print axioms XuGap.ConnectedGas.decorated_tail
