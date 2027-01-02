import PhysicalWindows.Projection
import OriginalActualFullGramEnergy851

/-! Count centers against one row or error coordinate. A physical link has exactly four possible directions at its initial site and three real components per direction. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851 OccupiedCover
open Sprint19 ActualFullGramEnergy851
variable {n : ℕ} [NeZero n] {I F : Type} {R : ℕ}

def near (R : ℕ) (x z : Coordinate n) :=
  nativeSupDist (anchor x.1.1) (anchor z.1.1) ≤ R

def neighborhood [Fintype F] (R : ℕ) (a : F → Coordinate n) (x : Coordinate n) : Finset F :=
  Finset.univ.filter (fun j => nativeSupDist (anchor x.1.1) (anchor (a j).1.1) ≤ R)

theorem in_neighborhood [Fintype F] {a : F → Coordinate n} {x : Coordinate n} {j : F} :
    j ∈ neighborhood R a x ↔ near R x (a j) := by
  simp only [neighborhood,near,Finset.mem_filter,Finset.mem_univ,true_and]

def multiplicity (R : ℕ) := (2*R+1)^4*4*3

theorem count_ball {s : Finset (Coordinate n)} (z : Coordinate n) (h : ∀ x ∈ s, near R x z) :
    s.card ≤ multiplicity R := by
  let v : Coordinate n → Site n × Fin 4 × Fin 3 := fun y => (anchor y.1.1,y.1.2,y.2)
  have hi : Function.Injective v := by
    intro x y e
    simp only [v,Prod.mk.injEq] at e
    exact Prod.ext (Prod.ext (Guarded.anchor_injective e.1) e.2.1) e.2.2
  have m : Set.MapsTo v (s : Set (Coordinate n))
      ((actualSiteBall R (anchor z.1.1) ×ˢ (Finset.univ : Finset (Fin 4 × Fin 3))) :
        Finset (Site n × Fin 4 × Fin 3)) := by
    intro x hx
    refine Finset.mem_product.mpr ⟨distInBall R (anchor z.1.1) (anchor x.1.1) ?_,Finset.mem_univ _⟩
    rw [distance_symm]
    exact h x hx
  have b := Finset.card_le_card_of_injOn v m hi.injOn
  rw [Finset.card_product,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at b
  unfold multiplicity
  rw [Nat.mul_assoc _ 4 3]
  exact b.trans (Nat.mul_le_mul_right _ (ballCard R _))

theorem incidence [Fintype F] [DecidableEq F] (s : Finset (Coordinate n))
    (a : F → Coordinate n) (j : F) :
    (s.filter (fun x => j ∈ neighborhood R a x)).card ≤ multiplicity R :=
  count_ball (a j) fun _ hx => in_neighborhood.mp (Finset.mem_filter.mp hx).2

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.near
#print axioms XuGap.PhysicalWindows.neighborhood
#print axioms XuGap.PhysicalWindows.in_neighborhood
#print axioms XuGap.PhysicalWindows.multiplicity
#print axioms XuGap.PhysicalWindows.count_ball
#print axioms XuGap.PhysicalWindows.incidence
