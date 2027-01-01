import ActualMidpointPackedXY

/-! Actual half generator trace zero and Hermitian, from physical on-site
Wilson rows and admitted cutoff (not an assumed abstract receiver). -/
namespace Paper.ActualMidpointTrace
open Matrix Step18Aux.Boundary
open Paper.ActualWilsonHeatRows Paper.ActualMidReflection
open Paper.ActualMidpointRawBlock Paper.ActualMidpointAssembleCross
open Paper.ActualMidpointSameHalf
noncomputable section
variable {N : ℕ+}

theorem no_unit_self (hn : N.val≠1) (x : Lattice N) (i : Fin 4) :
    x+unitStep i≠x := by
  intro h
  have hi := congrFun h i
  change x i+(unitStep (N:=N) i) i=x i at hi
  rw [unitStep,Pi.single_eq_same] at hi
  have hz : (1:ZMod N.val)=0 := by simpa using add_left_cancel (hi.trans (add_zero (x i)).symm)
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_one'' hn,ZMod.val_zero] at hv
  omega

theorem physicalHalfH_diag (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (G : BField N 3) (f : PField N 3) (p : HalfRow (N:=N) P) :
    physicalHalfH P G f p p = 3 * gammaFive p.2.1 p.2.1 := by
  unfold physicalHalfH
  rw [H_expanded]
  simp only [Matrix.sub_apply,Matrix.sum_apply,Matrix.add_apply,H_forward_entry,H_backward_entry]
  simp [no_unit_self (by omega : N.val≠1),onSpin,Matrix.one_apply]

theorem physicalHalfH_trace (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (G : BField N 3) (f : PField N 3) :
    Matrix.trace (physicalHalfH P G f)=0 := by
  simp only [Matrix.trace,physicalHalfH_diag P hP hN]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro p _
  rw [Fintype.sum_prod_type,Fin.sum_univ_four]
  simp [gammaFive]
  norm_num

theorem physicalHalfH_hermitian (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (G : BField N 3) (f g : PField N 3)
    (hH : (hermitianWilson (retimedCut P 3)
      (fermionLinks (merge G f (reflectHalf N 3 g)))).IsHermitian) :
    (physicalHalfH P G f).IsHermitian := by
  ext p q
  rw [Matrix.conjTranspose_apply,← positive_block P hP hN G f g q p,
    ← positive_block P hP hN G f g p q]
  exact congrFun (congrFun hH (p.1.val,p.2.1,p.2.2))
    (q.1.val,q.2.1,q.2.2)

end
end Paper.ActualMidpointTrace
#print axioms Paper.ActualMidpointTrace.physicalHalfH_trace
#print axioms Paper.ActualMidpointTrace.physicalHalfH_hermitian
