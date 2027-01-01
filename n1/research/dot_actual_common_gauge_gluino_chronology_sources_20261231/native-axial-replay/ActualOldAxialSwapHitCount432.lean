import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Erase
import Mathlib.Tactic

/-! Exact finite geometric multiplicity of the original (10.1)
axial edge slide in a four-dimensional lifted cube, before periodization.
Fixed ordered axes i,j and fixed lower face coordinates. The slide
sets the tip i-coordinate, unique lower j-coordinate, and one endpoint
in each of the other two axes. Free coordinates are precisely five.
This proves the actual incidence superset cardinal, not the path-slide
bijection itself (the latter uses actual original signed path words). -/
set_option autoImplicit false
noncomputable section
namespace Step17Source.Occupied.Marked
abbrev OldAxialPatchIndex432 (p:ℕ):=Fin 4→Fin p
abbrev OldAxialOtherAxes432 (i j:Fin 4):={k:Fin 4 // k≠i ∧ k≠j}

/-- One occurrence is (root, positive edge tail, lower j step).
The constraints are the literal geometry of swapping an extra +i edge
across the signed j group of the actual coordinate-order path.
Allowing all root/tip pairs with these constraints only enlarges the
actual valid in-patch segment occurrence set. -/
abbrev OldAxialPossibleHit432 (p:ℕ)(σ:Equiv.Perm (Fin 4))(i j:Fin 4)
    (face:OldAxialPatchIndex432 p):Type:=
  {a:OldAxialPatchIndex432 p×OldAxialPatchIndex432 p×Fin p //
    a.2.1 i=face i ∧ a.2.2=face j ∧
    ∀ k:Fin 4,k≠i→k≠j→
      (if σ.symm k<σ.symm j then a.2.1 k else a.1 k)=face k}

instance (p:ℕ)(σ:Equiv.Perm (Fin 4))(i j:Fin 4)(face:OldAxialPatchIndex432 p):
    Fintype (OldAxialPossibleHit432 p σ i j face):=by
  classical
  exact Fintype.ofFinite _

def actualOldAxialPossibleHitCode432 {p:ℕ}{σ:Equiv.Perm (Fin 4)}{i j:Fin 4}
    {face:OldAxialPatchIndex432 p}(a:OldAxialPossibleHit432 p σ i j face):
    Fin p×Fin p×Fin p×(OldAxialOtherAxes432 i j→Fin p):=
  (a.val.1 i,a.val.1 j,a.val.2.1 j,
    fun k=>if σ.symm k.val<σ.symm j then a.val.1 k.val else a.val.2.1 k.val)

theorem actualOldAxialPossibleHitCode_injective432 {p:ℕ}{σ:Equiv.Perm (Fin 4)}
    {i j:Fin 4}{face:OldAxialPatchIndex432 p}(hij:i≠j):
    Function.Injective (actualOldAxialPossibleHitCode432 (p := p) (σ := σ) (i := i) (j := j) (face := face)):=by
  intro a b h
  have hri:=congrArg Prod.fst h
  have hrj:=congrArg (fun w=>w.2.1) h
  have hxj:=congrArg (fun w=>w.2.2.1) h
  have hrest:=congrArg (fun w=>w.2.2.2) h
  have hxi:a.val.2.1 i=b.val.2.1 i:=a.property.1.trans b.property.1.symm
  apply Subtype.ext
  apply Prod.ext
  · funext k
    by_cases hi:k=i
    · subst k; exact hri
    by_cases hj:k=j
    · subst k; exact hrj
    have hf:=congrFun hrest ⟨k,hi,hj⟩
    change (if σ.symm k<σ.symm j then a.val.1 k else a.val.2.1 k)=
      (if σ.symm k<σ.symm j then b.val.1 k else b.val.2.1 k) at hf
    have ha:=a.property.2.2 k hi hj
    have hb:=b.property.2.2 k hi hj
    by_cases horder:σ.symm k<σ.symm j
    · simpa only [horder,if_true] using hf
    · simp only [horder,if_false] at ha hb
      exact ha.trans hb.symm
  · apply Prod.ext
    · funext k
      by_cases hi:k=i
      · subst k; exact hxi
      by_cases hj:k=j
      · subst k; exact hxj
      have hf:=congrFun hrest ⟨k,hi,hj⟩
      change (if σ.symm k<σ.symm j then a.val.1 k else a.val.2.1 k)=
        (if σ.symm k<σ.symm j then b.val.1 k else b.val.2.1 k) at hf
      have ha:=a.property.2.2 k hi hj
      have hb:=b.property.2.2 k hi hj
      by_cases horder:σ.symm k<σ.symm j
      · simp only [horder,if_true] at ha hb
        exact ha.trans hb.symm
      · simpa only [horder,if_false] using hf
    · exact a.property.2.1.trans b.property.2.1.symm

theorem actualOldAxialOtherCard432 (i j:Fin 4)(hij:i≠j):
    Fintype.card (OldAxialOtherAxes432 i j)=2:=by
  classical
  let S:Finset (Fin 4):=(Finset.univ.erase i).erase j
  let e : OldAxialOtherAxes432 i j ≃ ↥S :=
    { toFun := fun k => ⟨k.val, by simp [S,k.property.1,k.property.2]⟩
      invFun := fun k => ⟨k.val, by
        have h := k.property
        change k.val ∈ S at h
        simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at h
        exact ⟨h.2,h.1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hj:j∈(Finset.univ:Finset (Fin 4)).erase i:=by simp [hij.symm]
  calc
    _=Fintype.card (↥S):=Fintype.card_congr e
    _=2:=by
      simp only [Fintype.card_coe,S,Finset.card_erase_of_mem hj,
        Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]

theorem actualOldAxialPossibleHitCount432 (p:ℕ)(σ:Equiv.Perm (Fin 4))(i j:Fin 4)
    (hij:i≠j)(face:OldAxialPatchIndex432 p):
    Fintype.card (OldAxialPossibleHit432 p σ i j face)≤p^5:=by
  calc
    _≤Fintype.card (Fin p×Fin p×Fin p×(OldAxialOtherAxes432 i j→Fin p)):=
      Fintype.card_le_of_injective _ (actualOldAxialPossibleHitCode_injective432 hij)
    _=_:=by simp [Fintype.card_prod,Fintype.card_fun,actualOldAxialOtherCard432 i j hij] <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldAxialPossibleHitCount432
