import ActualOrdinaryPhysicalPairTransverseCount432

/-! True physical coarse-root/lift incidence on the actual
ordinary rectangle. All periodic lifted representatives are
retained; the same relative residue class cannot multiply by
global volume or by an extra wrap. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N M:ℕ+}

abbrev ActualPhysicalRectangleRootFiber432 (step:ActualOrdinaryHistoryStep)(e:Paper.Lattice N):Type:=
  {yr:Paper.Lattice M×ActualOrdinaryStationaryRectangle432 step//
    actualOrdinaryPeriodicLift (actualSmoothRoot step.L yr.1)
      (actualOrdinaryStationaryRectangleLift432 step yr.2)=e}

instance (step:ActualOrdinaryHistoryStep)(e:Paper.Lattice N):
    Fintype (ActualPhysicalRectangleRootFiber432 (M:=M) step e):=
  Fintype.ofFinite _

theorem actualRectangleRootResidueCoord432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(e:Paper.Lattice N)
    (a b:ActualPhysicalRectangleRootFiber432 (M:=M) step e)(i:Fin 4):
    (a.val.2 i).val%step.L=(b.val.2 i).val%step.L:=by
  have he:=congrFun (a.property.trans b.property.symm) i
  let L:ℤ:=step.L
  let y:ℤ:=(a.val.1 i).val
  let y':ℤ:=(b.val.1 i).val
  let r:ℤ:=(a.val.2 i).val
  let r':ℤ:=(b.val.2 i).val
  let C:ℤ:=(((step.L-1)/2:ℕ):ℤ)
  let R:ℤ:=actualOrdinaryStationaryPatchRadius432 step
  have hInt:((L*y+C+r-R:ℤ):ZMod N.val)=((L*y'+C+r'-R:ℤ):ZMod N.val):=by
    unfold L y y' r r' C R
    push_cast
    simpa [actualOrdinaryPeriodicLift,actualSmoothRoot,actualOrdinaryStationaryRectangleLift432,sub_eq_add_neg,add_assoc] using he
  obtain ⟨q,hq⟩: (N.val:ℤ)∣(L*y'+C+r'-R)-(L*y+C+r-R):=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hInt
  have hN:(N.val:ℤ)=L*(M.val:ℤ):=by exact_mod_cast hNM
  have hdiv:L∣r'-r:=by
    refine ⟨(M.val:ℤ)*q-(y'-y),?_⟩
    rw [hN] at hq
    linear_combination hq
  have hmod:r%L=r'%L:=(Int.modEq_iff_dvd.mpr hdiv)
  unfold L r r' at hmod
  exact_mod_cast hmod

theorem actualRectangleRootSameRelativeCoord432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(e:Paper.Lattice N)
    (a b:ActualPhysicalRectangleRootFiber432 (M:=M) step e)(i:Fin 4)
    (hr:(a.val.2 i).val=(b.val.2 i).val):a.val.1 i=b.val.1 i:=by
  have he:=congrFun (a.property.trans b.property.symm) i
  let L:ℤ:=step.L
  let y:ℤ:=(a.val.1 i).val
  let y':ℤ:=(b.val.1 i).val
  let r:ℤ:=(a.val.2 i).val
  let C:ℤ:=(((step.L-1)/2:ℕ):ℤ)
  let R:ℤ:=actualOrdinaryStationaryPatchRadius432 step
  have hInt:((L*y+C+r-R:ℤ):ZMod N.val)=((L*y'+C+r-R:ℤ):ZMod N.val):=by
    unfold L y y' r C R
    push_cast
    simpa [actualOrdinaryPeriodicLift,actualSmoothRoot,actualOrdinaryStationaryRectangleLift432,
      hr,sub_eq_add_neg,add_assoc] using he
  obtain ⟨q,hq⟩: (N.val:ℤ)∣(L*y'+C+r-R)-(L*y+C+r-R):=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hInt
  have hN:(N.val:ℤ)=L*(M.val:ℤ):=by exact_mod_cast hNM
  have hL:L≠0:=by exact_mod_cast step.hL.ne'
  have hcancel:y'-y=(M.val:ℤ)*q:=by
    apply mul_left_cancel₀ hL
    rw [hN] at hq
    linear_combination hq
  have hdiv:(M.val:ℤ)∣y'-y:=⟨q,hcancel⟩
  have hcast:((y:ℤ):ZMod M.val)=((y':ℤ):ZMod M.val):=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdiv
  simpa [y,y',ZMod.natCast_zmod_val] using hcast

/-- Quotient coordinates of the relative lift give an explicit
injection of the genuine root/relative-lift incidence fiber.
The residue is determined by the fixed physical edge. -/
def actualPhysicalRectangleRootFiberEmbedding432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(e:Paper.Lattice N):
    ActualPhysicalRectangleRootFiber432 (M:=M) step e↪
      (Fin 4→Fin ((2*actualOrdinaryStationaryPatchRadius432 step)/step.L+1)) where
  toFun a i:=⟨(a.val.2 i).val/step.L,by
    have h:=(a.val.2 i).isLt
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
  inj' :=by
    intro a b h
    apply Subtype.ext
    have hr:∀i,(a.val.2 i).val=(b.val.2 i).val:=by
      intro i
      have hq:=congrArg Fin.val (congrFun h i)
      have hR:=actualRectangleRootResidueCoord432 step hNM e a b i
      have h1:=Nat.mod_add_div (a.val.2 i).val step.L
      have h2:=Nat.mod_add_div (b.val.2 i).val step.L
      rw [hq,hR] at h1
      omega
    apply Prod.ext
    · funext i
      exact actualRectangleRootSameRelativeCoord432 step hNM e a b i (hr i)
    · funext i; exact Fin.ext (hr i)

theorem actualPhysicalRectangleRootIncidence432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(e:Paper.Lattice N):
    Fintype.card (ActualPhysicalRectangleRootFiber432 (M:=M) step e)≤
      ((2*actualOrdinaryStationaryPatchRadius432 step)/step.L+1)^4:=by
  have h:=Fintype.card_le_of_injective (actualPhysicalRectangleRootFiberEmbedding432 step hNM e)
    (actualPhysicalRectangleRootFiberEmbedding432 step hNM e).injective
  simpa [Fintype.card_fun] using h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalRectangleRootIncidence432
