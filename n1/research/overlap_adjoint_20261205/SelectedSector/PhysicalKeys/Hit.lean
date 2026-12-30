import PhysicalKeys.Rooted
import OccupiedCover.Budget

/-! Prescribed-site estimate for the independent vertex majorants. The larger roster includes all absent receivers with their full price. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths OccupiedCover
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
    (pp : 0 ≤ δ) (large : 2*δ*(tileCount H:ℝ) ≤ L)
    (pos : 0 < b) (ma : a ≤ 2*b) (hη : 0 ≤ η)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (X (key i j)) ∈ old i)
variable (ha : 0 ≤ α) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (op : A.cap (s/R^3)) (p : C.cap (B*R^2))

def hit (o : Index) (H j b a : ℕ) (z : Site m) (δ : ℝ)
    (X : Fin N → ActualFiniteSU2OverlapU01.Site (L*m)) (D : letter A C k → chains (L*m))
    (t : roster A C k key s q h) :=
  hitWeight b j δ z (extended o H (fun t => old t.1) (fun t => X ∘ key t.1)
    (paths A C k key D) b a t) (span (fun t => old t.1) (paths A C k key D) a t)

include g pp large pos ma hη base occ ha pr cap hs hb cut op p in
theorem vertex_hit (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pay : ∀ u (v : Finset I), (∀ i ∈ v, root i = u) →
      ∑ i ∈ v, Real.exp (coverNumber a (old i)) * w i * (widthCost s q 1 B/R^3)^(d i) ≤ η)
    (v : Finset (roster A C k key (s/R^3) q h)) :
    ∑ t ∈ v, hit A C k key old o H j b a z δ X D t * net A C k key D w t ≤
      hitCost L b H j δ η :=
  read_hit (I := roster A C k key (s/R^3) q h) (degree := fun t => d t.1)
    (L := L) (n := m) (a := a) (b := b)
    o H j (fun t => root t.1) (fun t => old t.1) (fun t => X ∘ key t.1)
    (paths A C k key D) z pp large pos ma hη
    (net_nonneg A C k key D w hw (div_nonneg hs (pow_nonneg pr.le 3)) ((pow_pos pr 3).trans_le cap).le)
    (fun t => base t.1) (fun t i => occ t.1 i)
    (fun t i => (g.localReads ⟨key t.1 i, selection A C k key t i⟩).joined)
    (root_budget A C k key root old ha pr cap hs hb cut op p w hw pay) v

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.hit
#print axioms XuGap.PhysicalKeys.vertex_hit
