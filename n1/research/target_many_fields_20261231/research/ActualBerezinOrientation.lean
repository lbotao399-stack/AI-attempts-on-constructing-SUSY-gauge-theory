import ActualLinkedSupport

/-! Fixed original lexicographic slot order and literal owner Berezin
orientation. No Pfaffian invertibility, gauge-dependent phase, or density
comparison. -/
namespace Step17Source.Occupied.Orientation
noncomputable section
open Matrix Complex
open Step17Source.Occupied.Reindex
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (slotOrder slotCount)
variable (N : ℕ+)

/-- Actual original slot order in the physical owner's component type. -/
def originalOrder : Paper.Component N ≃ Fin (slotCount N.val) :=
  (slotEquiv N (targetCut N)).symm.trans (slotOrder N.val)

theorem card_slots : Fintype.card (Paper.Component N) = slotCount N.val := by
  simpa using Fintype.card_congr (originalOrder N)

def targetOrder : Paper.Component N ≃ Fin (slotCount N.val) :=
  (Fintype.equivFin (Paper.Component N)).trans (finCongr (card_slots N))

/-- Fixed permutation from the literal Paper top order to original order. -/
def relativePerm : Equiv.Perm (Paper.Component N) :=
  (targetOrder N).trans (originalOrder N).symm

def orientationSign : ℂ := ((Equiv.Perm.sign (relativePerm N) : ℤ) : ℂ)

theorem orientationSign_ne : orientationSign N ≠ 0 := by
  unfold orientationSign
  exact Int.cast_ne_zero.mpr (Units.ne_zero _)

/-- Original-relative Berezin coefficient functional on the same actual
Grassmann algebra, including all subtop and supertop degrees. -/
def originalBerezin : Paper.Grassmann N →ₗ[ℂ] ℂ :=
  ExteriorAlgebra.liftAlternating fun k => if h : Fintype.card (Paper.Component N) = k then
    (Pi.basisFun ℂ (Paper.Component N)).det.domDomCongr
      ((originalOrder N).trans (finCongr ((card_slots N).symm.trans h))) else 0

/-- Entire linear functional equality, not just a Pfaffian at nonzero
determinant. The sign is independent of the gauge, insertion and degree. -/
theorem berezin_orientation :
    (Paper.berezin (N:=N)) = orientationSign N • originalBerezin N := by
  apply ExteriorAlgebra.lhom_ext
  intro k
  ext v
  simp only [LinearMap.compAlternatingMap_apply,LinearMap.smul_apply,smul_eq_mul]
  unfold Paper.berezin originalBerezin
  rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,ExteriorAlgebra.liftAlternating_apply_ιMulti]
  split_ifs with h
  · rw [AlternatingMap.domDomCongr_apply,AlternatingMap.domDomCongr_apply]
    let orig : Paper.Component N ≃ Fin k :=
      (originalOrder N).trans (finCongr ((card_slots N).symm.trans h))
    let targ : Paper.Component N ≃ Fin k := (Fintype.equivFin _).trans (finCongr h)
    change (Pi.basisFun ℂ (Paper.Component N)).det (v ∘ targ) =
      orientationSign N * (Pi.basisFun ℂ (Paper.Component N)).det (v ∘ orig)
    have e : (v ∘ targ) = (v ∘ orig) ∘ relativePerm N := by
      funext p
      simp only [Function.comp_apply]
      congr 1
      apply Fin.ext
      change (Fintype.equivFin (Paper.Component N) p).val = (originalOrder N (relativePerm N p)).val
      simp [relativePerm,targetOrder]
    rw [e,AlternatingMap.map_perm]
    unfold orientationSign
    change (Equiv.Perm.sign (relativePerm N) : ℤ) • ((Pi.basisFun ℂ (Paper.Component N)).det (v ∘ orig)) = _
    rw [zsmul_eq_mul]
  · simp

theorem original_top :
    originalBerezin N (List.ofFn fun i => Paper.gluino ((originalOrder N).symm i)).prod = 1 := by
  unfold originalBerezin
  have h := ExteriorAlgebra.liftAlternating_apply_ιMulti (R:=ℂ)
    (fun k => if h : Fintype.card (Paper.Component N) = k then
      (Pi.basisFun ℂ (Paper.Component N)).det.domDomCongr
      ((originalOrder N).trans (finCongr ((card_slots N).symm.trans h))) else 0)
    (fun i : Fin (slotCount N.val) => (Pi.single ((originalOrder N).symm i) 1 : Paper.Component N → ℂ))
  rw [ExteriorAlgebra.ιMulti_apply] at h
  refine h.trans ?_
  rw [dif_pos (card_slots N)]
  change (Pi.basisFun ℂ (Paper.Component N)).det (fun p => _) = 1
  convert (Pi.basisFun ℂ (Paper.Component N)).det_self using 2
  funext p
  simp

theorem target_original_top :
    Paper.berezin (List.ofFn fun i => Paper.gluino ((originalOrder N).symm i)).prod =
      orientationSign N := by
  rw [berezin_orientation,LinearMap.smul_apply,smul_eq_mul,original_top,mul_one]

/-- Step11's period condition implies the actual original finite geometry
has even side at least two. The kernel/support/ordering lemmas do not
assert that all positive N are even. -/
def geometryOfStep11 (B M : ℕ+) (h : N=M*2*B) :
    XuGap.ActualFiniteSU2OverlapU01.Geometry := {
  n := N.val
  lower := by
    have h' : N.val=M.val*2*B.val := congrArg PNat.val h
    rw [h']
    have hm := M.pos
    have hb := B.pos
    nlinarith
  even := by
    have h' : N.val=M.val*2*B.val := congrArg PNat.val h
    refine ⟨M.val*B.val,?_⟩
    rw [h']
    ring
}

@[simp] theorem step11_geometry_side (B M : ℕ+) (h : N=M*2*B) :
    (geometryOfStep11 N B M h).n=N.val := rfl

end
end Step17Source.Occupied.Orientation

#print axioms Step17Source.Occupied.Orientation.card_slots
#print axioms Step17Source.Occupied.Orientation.orientationSign_ne
#print axioms Step17Source.Occupied.Orientation.berezin_orientation
#print axioms Step17Source.Occupied.Orientation.original_top
#print axioms Step17Source.Occupied.Orientation.target_original_top
#print axioms Step17Source.Occupied.Orientation.geometryOfStep11
