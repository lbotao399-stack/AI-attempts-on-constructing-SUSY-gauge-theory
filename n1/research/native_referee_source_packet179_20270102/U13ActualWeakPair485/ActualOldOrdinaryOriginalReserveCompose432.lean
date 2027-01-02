import ActualOldOrdinaryOriginalPathReserve432
/-! Compose literal rate changes without altering any occurrence.
The spare rate buys the quadratic actual concatenated route moment
needed in original grouped product Stokes. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
set_option maxHeartbeats 900000
variable {I J Read:Type}

def ActualOldOrdinaryOriginalPathReserve432.trans {a b:ℝ}{A B C:ActualCountableColorPath I J Read}
    (hA:ActualOldOrdinaryOriginalPathReserve432 a A B)(hB:ActualOldOrdinaryOriginalPathReserve432 b B C):
    ActualOldOrdinaryOriginalPathReserve432 (a+b) A C where
  equiv i j:=(hA.equiv i j).trans (hB.equiv i j)
  coeff_eq i j p:=(hA.coeff_eq i j p).trans (hB.coeff_eq i j (hA.equiv i j p))
  lift_eq i j p:=(hA.lift_eq i j p).trans (hB.lift_eq i j (hA.equiv i j p))
  reads_eq i j p:=(hA.reads_eq i j p).trans (hB.reads_eq i j (hA.equiv i j p))
  reserve i j p:=by
    rw [add_mul,Real.exp_add,←mul_assoc]
    refine (mul_le_mul_of_nonneg_right (hA.reserve i j p) (Real.exp_pos _).le).trans ?_
    rw [hA.lift_eq]
    exact hB.reserve i j (hA.equiv i j p)

def ActualOldOrdinaryOriginalPathReserve432.weaken {a b:ℝ}{A B:ActualCountableColorPath I J Read}
    (h:ActualOldOrdinaryOriginalPathReserve432 b A B)(hab:a≤b):
    ActualOldOrdinaryOriginalPathReserve432 a A B where
  equiv:=h.equiv
  coeff_eq:=h.coeff_eq
  lift_eq:=h.lift_eq
  reads_eq:=h.reads_eq
  reserve i j p:=by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab ?_)) (A.weight_nonneg _ _ _)).trans (h.reserve i j p)
    unfold actualOldOrdinaryReserveLiftLength432
    positivity

theorem actualOldOrdinaryOriginalGroupedProductLength432(u v:LiftVector):
    (((canonicalRoute u++canonicalRoute v).length+2*(canonicalRoute (u+v)).length:ℕ):ℝ)≤
      3*(actualOldOrdinaryReserveLiftLength432 u+actualOldOrdinaryReserveLiftLength432 v):=by
  rw [List.length_append,canonicalRoute_length,canonicalRoute_length,canonicalRoute_length]
  unfold actualOldOrdinaryReserveLiftLength432 actualOrdinaryEllCoverLength432
  have h:=actualOldOrdinaryCoverLengthAdd432 u v
  unfold actualOrdinaryEllCoverLength432 at h
  simp only [Pi.add_apply] at h
  exact_mod_cast (show (∑ i,(u i).natAbs)+(∑ i,(v i).natAbs)+2*(∑ i,(u i+v i).natAbs)≤
    3*((∑ i,(u i).natAbs)+(∑ i,(v i).natAbs)) by omega)

theorem actualOldOrdinaryOriginalGroupedProductMoment432(a x y:ℝ)(ha:0<a)(hx:0≤x)(hy:0≤y):
    (3*(x+y))^2*Real.exp (a*(x+y))≤(6/a)^2*Real.exp (2*a*x)*Real.exp (2*a*y):=by
  have h:3*(x+y)≤(6/a)*Real.exp ((a/2)*(x+y)):=by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ha).2
    have hh:=Real.add_one_le_exp ((a/2)*(x+y))
    nlinarith
  calc
    _≤((6/a)*Real.exp ((a/2)*(x+y)))^2*Real.exp (a*(x+y)):=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) (by positivity)
    _=(6/a)^2*Real.exp ((2:ℝ)*((a/2)*(x+y))+a*(x+y)):=by
      rw [mul_pow,←Real.exp_nat_mul,mul_assoc,←Real.exp_add]
      norm_cast
    _=_:=by rw [mul_assoc,←Real.exp_add];congr 2;ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalPathReserve432.trans
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalPathReserve432.weaken
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedProductLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedProductMoment432
