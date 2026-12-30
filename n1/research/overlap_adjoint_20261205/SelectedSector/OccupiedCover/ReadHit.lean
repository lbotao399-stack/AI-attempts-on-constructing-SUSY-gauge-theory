import OccupiedCover.HitSum
import OccupiedCover.LinkMargins

/-! The input anchor lies in the old support. Sums of all attached labels pay their complete output cover with arbitrary fixed polynomial moments. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {n L d a b : ℕ} [NeZero n] [NeZero L]
    {X : Fin d → ActualFiniteSU2OverlapU01.Site (L*n)} {D : Fin d → chains (L*n)}
    {s : Finset (Site (L*n))}

variable {I : Type} {degree : I → ℕ} (o : Index) (H p : ℕ)
    (root : I → Site (L*n)) (old : I → Finset (Site (L*n)))
    (loc : ∀ i, Fin (degree i) → ActualFiniteSU2OverlapU01.Site (L*n))
    (paths : ∀ i, Fin (degree i) → chains (L*n))
    {A η : ℝ} {P : I → ℝ}

def span (a : ℕ) (i : I) :=
  coverNumber a (old i) + ∑ j, (paths i j).size

def extended (b a : ℕ) (i : I) :=
  thick L n o H b (attached (old i) (loc i) (paths i) a)

theorem read_hit (z : Site n) (ha : 0 ≤ A) (large : 2*A*(tileCount H:ℝ) ≤ L)
    (hb : 0 < b) (ma : a ≤ 2*b) (hη : 0 ≤ η) (hP : ∀ i, 0 ≤ P i)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (loc i j) ∈ old i)
    (walk : ∀ i j, (paths i j).joins a (loc i j))
    (price : ∀ u (w : Finset I), (∀ i ∈ w, root i = u) →
      ∑ i ∈ w, Real.exp (span old paths a i) * P i ≤ η)
    (v : Finset I) :
    (∑ i ∈ v, hitWeight b p A z (extended o H old loc paths b a i)
      (span old paths a i) * P i) ≤ hitCost L b H p A η :=
  weighted_hits o z p root _ _ ha large hη hP
    (fun i => point (original_sites (base i)))
    (fun i => by simpa only [span,add_assoc] using component_price o H hb ma (occ i) (walk i) (Finset.Subset.refl _)) price v

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.span
#print axioms XuGap.OccupiedCover.extended
#print axioms XuGap.OccupiedCover.read_hit
