import SectorGap.DipoleOpen

/-!
# Both time orderings from a sideways half space

Rotate once so the available pairs are ordered in a spatial
coordinate. Both time chambers meet that half space. This
argument imposes no parity condition on the defect.
-/

noncomputable section
open scoped Topology Matrix
open Filter Function GoT LatticeGap LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Split
namespace SectorGap.Dipole

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

def side (G : Points) (V : Label) : Prop :=
  ∀ W (x : Fin 2 → E4), x 0 1 < x 1 1 → G 2 x ![V,W] = 0

theorem move_side (rot : RotationClauses G o) {V : Label} (h : early G V) :
    ∃ (A C : SL2), side G (o.rot (A,C)⁻¹ V) := by
  obtain ⟨A,C,hA,hC,R,_,e,t⟩ := LatticeDag.Split.quarter
  refine ⟨A,C,?_⟩
  intro W x hx
  have y : R (x 0) 0 < R (x 1) 0 := by rw [t,t]; exact hx
  have a := rot.covariant 2 A C hA hC x (fun j => R (x j)) (apart_at 1 hx)
    (fun j => e _) ![o.rot (A,C)⁻¹ V,W]
  have l : (fun j => o.rot (A,C) (![o.rot (A,C)⁻¹ V,W] j)) = ![V,o.rot (A,C) W] := by
    funext j
    fin_cases j
    · exact rot_inv (A,C) V
    rfl
  rw [l] at a
  exact a.symm.trans (h _ _ y)

theorem positive_side (B : Built S G o M) {U : Label} (z : side G U) : early G U := by
  let O : Set (Fin 2 → E4) := {x | x 0 0 < x 1 0} ∩ {x | x 0 1 < x 1 1}
  have op : IsOpen O := (isOpen_lt (coord 0 0) (coord 1 0)).inter
    (isOpen_lt (coord 0 1) (coord 1 1))
  have ne : O.Nonempty := ⟨![0,EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1],
    by norm_num [O,EuclideanSpace.single_apply]⟩
  exact extend B op ne (fun _ m => m.1) (fun W x m => z W x m.2)

theorem reverse (rot : RotationClauses G o) (V W : Label) {x : Fin 2 → E4} (hx : Injective x) :
    G 2 (fun j => -x j) ![o.rot (-1,1) V, o.rot (-1,1) W] = G 2 x ![V,W] := by
  have e : (fun j => o.rot (-1,1) (![V,W] j)) = ![o.rot (-1,1) V,o.rot (-1,1) W] := by
    funext j; fin_cases j <;> rfl
  rw [← e]
  exact rot.covariant 2 (-1) 1 LatticeDag.Split.neg_one_unitary (one_mem _) x _
    hx (fun j => euc_neg (x j)) _

theorem negative_side (B : Built S G o M) (rot : RotationClauses G o)
    {U : Label} (z : side G U) : early G (o.rot (-1,1) U) := by
  let O : Set (Fin 2 → E4) := {x | x 0 0 < x 1 0} ∩ {x | x 1 1 < x 0 1}
  have op : IsOpen O := (isOpen_lt (coord 0 0) (coord 1 0)).inter
    (isOpen_lt (coord 1 1) (coord 0 1))
  have ne : O.Nonempty := ⟨![0,EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1],
    by norm_num [O,EuclideanSpace.single_apply]⟩
  refine extend B op ne (fun _ m => m.1) ?_
  intro W x hx
  have h : Injective (fun j => -x j) := fun _ _ e => apart_at 0 hx.1 (neg_injective e)
  have v := reverse rot U (o.rot (-1,1)⁻¹ W) h
  rw [rot_inv,show (fun j => - -x j) = x by simp] at v
  exact v.trans (z _ _ (neg_lt_neg hx.2))

end SectorGap.Dipole

#print axioms SectorGap.Dipole.move_side
#print axioms SectorGap.Dipole.positive_side
#print axioms SectorGap.Dipole.reverse
#print axioms SectorGap.Dipole.negative_side
