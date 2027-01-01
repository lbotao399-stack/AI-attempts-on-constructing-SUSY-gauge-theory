import ActualFreeCovarianceDerivatives432

/-! Full-index T current covariance and its exact divergence in
the original old spin/color frame. Actual increasing-plane raw
rows are matched to this full-index sum by antisymmetry. -/
namespace ChargeCalibration
open LatticeGap LatticeDag.FieldNodes LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators ContDiff Matrix
noncomputable section

def oldTkernel (x : R4) (μ l α β : Fin 4) : ℂ :=
  3*∑ j : Fin 4,∑ k : Fin 4,∑ a : Fin 4,∑ b : Fin 4,
    curvatureKernel μ j l k x * gammaSpin j α a *
      spinorKernel a b x * gammaSpin k β b

def oldTdiv (x : R4) (l α β : Fin 4) : ℂ :=
  3*∑ μ : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ a : Fin 4,∑ b : Fin 4,
    (curvatureFirst x μ μ j l k * gammaSpin j α a *
       spinorKernel a b x * gammaSpin k β b+
     curvatureKernel μ j l k x * gammaSpin j α a *
       spinorFirst x μ a b * gammaSpin k β b)

theorem oldTkernel_smooth (μ l α β : Fin 4) :
    ContDiffOn ℝ ∞ (fun x=>oldTkernel x μ l α β) nz := by
  unfold oldTkernel
  apply contDiffOn_const.mul
  repeat' apply ContDiffOn.sum
  intro j _ k _ a _ b _
  exact (((curvature_smooth μ j l k).mul contDiffOn_const).mul
    (spinor_smooth a b)).mul contDiffOn_const

theorem oldTdiv_derivative (x : R4) (hx : x≠0) (l α β : Fin 4) :
    (∑ μ : Fin 4, partial μ (fun y=>oldTkernel y μ l α β) x) = oldTdiv x l α β := by
  have hd (μ j l k : Fin 4) : DifferentiableAt ℝ (curvatureKernel μ j l k) x :=
    ((curvature_smooth μ j l k).contDiffAt (nz_open.mem_nhds hx)).differentiableAt (by simp)
  have hs (a b : Fin 4) : DifferentiableAt ℝ (spinorKernel a b) x :=
    ((spinor_smooth a b).contDiffAt (nz_open.mem_nhds hx)).differentiableAt (by simp)
  unfold oldTkernel oldTdiv partial
  simp_rw [fderiv_const_mul,fderiv_sum,fderiv_mul,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply,smul_eq_mul,fderiv_const,ContinuousLinearMap.zero_apply]
  simp_rw [← partial,curvature_first x (normSq_pos x hx).ne',
    spinor_first x (normSq_pos x hx).ne',mul_zero,zero_mul,add_zero,zero_add]
  ring

/-- Maxwell kills the entire curvature-derivative contribution,
coefficient by coefficient. No cancellation with the spinor
gradient is required. -/
theorem oldTdiv_spinor_only (x : R4) (hx : x≠0) (l α β : Fin 4) :
    oldTdiv x l α β =
      3*∑ μ : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ a : Fin 4,∑ b : Fin 4,
        curvatureKernel μ j l k x * gammaSpin j α a *
          spinorFirst x μ a b * gammaSpin k β b := by
  unfold oldTdiv
  simp_rw [Finset.sum_add_distrib]
  have hz : (∑ μ : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ a : Fin 4,∑ b : Fin 4,
    curvatureFirst x μ μ j l k*gammaSpin j α a*spinorKernel a b x*gammaSpin k β b)=0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b _
    rw [←Finset.sum_mul,←Finset.sum_mul,←Finset.sum_mul,
       curvature_maxwell_row x (normSq_pos x hx).ne',zero_mul,zero_mul,zero_mul]
  rw [hz,zero_add]

/-- Exact original T-divergence equals the collaborator WickCurrent
when both are evaluated on the same physical free covariance. -/
theorem oldTdiv_wick (x : R4) (hx : x≠0) (l α β : Fin 4) :
    oldTdiv x l α β =
      ((12*κ^2/(oldRadius x:ℂ)^8) • wickCurrent (oldNormal x) l) α β := by
  rw [oldTdiv_spinor_only x hx]
  simp_rw [curvature_mirror x hx,spinor_gradient x hx]
  rw [← angularT_eq_wick]
  simp only [angularTPhysical,Matrix.smul_apply,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.transpose_apply,smul_eq_mul,Fin.sum_univ_four]
  ring

end
end ChargeCalibration

#print axioms ChargeCalibration.oldTdiv_spinor_only
#print axioms ChargeCalibration.oldTdiv_wick

namespace ChargeCalibration
open LatticeGap LatticeDag.FieldNodes LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

theorem curvature_antisym_left (x : R4) (a b c d : Fin 4) :
    curvatureKernel a b c d x = -curvatureKernel b a c d x := by
  unfold curvatureKernel
  ring

theorem curvature_antisym_right (x : R4) (a b c d : Fin 4) :
    curvatureKernel a b c d x = -curvatureKernel a b d c x := by
  unfold curvatureKernel
  ring

/-- Increasing-plane sum gives the full antisymmetric index
contraction. This is an identity only after evaluation on an
antisymmetric covariance A, never an equality of free Raw letters. -/
theorem T_increasing_contract (A : Fin 4→Fin 4→ℂ)
    (hA : ∀ i j,A i j= -A j i) (μ α β : Fin 4) :
    (∑ p : LowPlane,currentTCoeff μ α p β*A p.1.1 p.1.2) =
      ∑ j : Fin 4,gammaSpin j α β*A μ j := by
  classical
  have hz : ∀ i,A i i=0 := by
    intro i
    have h := hA i i
    linear_combination h/2
  have he : ∀ i j, (if i<j then A i j else if j<i then -A j i else 0)=A i j := by
    intro i j
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h]
    · simp [hz]
    · simp [h,not_lt.mpr h.le,←hA]
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp only [currentTCoeff,Finset.sum_filter,Fintype.sum_prod_type,Fin.sum_univ_four]
  fin_cases μ <;> simp [hA,hz] <;> ring

def currentPairMonoid (p : LowPlane) (β : Fin 4) (c : Fin 3) : FreeMonoid Factor :=
  FreeMonoid.ofList [(.curv [] p.1.1 p.1.2,c),(.gluino [] β,c)]

theorem rawT_basis_sum (μ α : Fin 4) :
    rawT μ α= ∑ p : LowPlane,∑ β : Fin 4,∑ c : Fin 3,
      currentTCoeff μ α p β • LinearJets.RadialGaussian.basisRaw (currentPairMonoid p β c) := by
  unfold rawT colorDotRaw
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro β _
  apply Finset.sum_congr rfl
  intro c _
  unfold LinearJets.RadialGaussian.basisRaw currentPairMonoid
  simp [word,FreeMonoid.ofList_cons,MonoidAlgebra.of_mul,map_mul,
    FreeAlgebra.equivMonoidAlgebraFreeMonoid]

theorem radial_expand_rawT (μ α : Fin 4) :
    LinearJets.RadialRaw.expand (rawT μ α)=rawT μ α := by
  simp [rawT,colorDotRaw,word,map_sum,map_mul,map_smul,
    radial_expand_curv_zero,radial_expand_gluino_zero]

/-- Exact two current Wick read after four finite color/plane/spin
sums, before full-index contraction. -/
def planeTkernel (x : R4) (μ l α β : Fin 4) : ℂ :=
  3*∑ p : LowPlane,∑ q : LowPlane,∑ a : Fin 4,∑ b : Fin 4,
    currentTCoeff μ α p a*currentTCoeff l β q b*
      curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 x*spinorKernel a b x

theorem planeT_eq_full (x : R4) (μ l α β : Fin 4) :
    planeTkernel x μ l α β=oldTkernel x μ l α β := by
  unfold planeTkernel oldTkernel
  congr 1
  -- Move each finite spin sum outside the plane sum using
  -- ordinary Fubini, then apply the antisymmetric covariance
  -- identity once in each plane slot.
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  -- fixed q and spin indices, left-plane contraction
  simp_rw [mul_assoc,←Finset.sum_mul]
  simp_rw [T_increasing_contract _ (fun i j=>curvature_antisym_left x i j _ _) _ _ _]
  -- fixed full left index and spin indices, right-plane contraction
  rw [Finset.sum_comm]
  simp_rw [T_increasing_contract _ (fun i j=>curvature_antisym_right x _ _ i j) _ _ _]
  simp [Finset.sum_comm,mul_assoc,mul_comm,mul_left_comm]

end
end ChargeCalibration

#print axioms ChargeCalibration.T_increasing_contract
#print axioms ChargeCalibration.rawT_basis_sum
#print axioms ChargeCalibration.planeT_eq_full

namespace ChargeCalibration
open LatticeGap GoT LatticeDag.FieldNodes LinearJets.RadialGaussian
open scoped BigOperators Matrix
noncomputable section

theorem bilinear_raw_sum {I J : Type*} [Fintype I] [Fintype J]
    (M : MultilinearMap ℂ (fun _ : Fin 2=>Raw) ℂ) (P : I→Raw) (Q : J→Raw) :
    M ![∑ i,P i,∑ j,Q j]=∑ i,∑ j,M ![P i,Q j] := by
  classical
  have e (a b : Raw) : (![a,b]:Fin 2→Raw)=Function.update (![0,b]:Fin 2→Raw) 0 a := by
    funext i
    fin_cases i <;> simp
  have f (a b : Raw) : (![a,b]:Fin 2→Raw)=Function.update (![a,0]:Fin 2→Raw) 1 b := by
    funext i
    fin_cases i <;> simp
  rw [e,M.map_update_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← e,f,M.map_update_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←f]

theorem bilinear_raw_smul (M : MultilinearMap ℂ (fun _ : Fin 2=>Raw) ℂ)
    (c d : ℂ) (P Q : Raw) :
    M ![c•P,d•Q]=c*d*M ![P,Q] := by
  have e (a b : Raw) : (![a,b]:Fin 2→Raw)=Function.update (![0,b]:Fin 2→Raw) 0 a := by
    funext i; fin_cases i <;> simp
  have f (a b : Raw) : (![a,b]:Fin 2→Raw)=Function.update (![a,0]:Fin 2→Raw) 1 b := by
    funext i; fin_cases i <;> simp
  rw [e,M.map_update_smul,←e,f,M.map_update_smul,←f,smul_eq_mul,smul_eq_mul,mul_assoc]

abbrev TPairIndex := LowPlane × Fin 4 × Fin 3

def TPairLetter (μ α : Fin 4) (t : TPairIndex) : Raw :=
  currentTCoeff μ α t.1 t.2.1 •
    LinearJets.RadialGaussian.basisRaw (currentPairMonoid t.1 t.2.1 t.2.2)

theorem rawT_finite_basis (μ α : Fin 4) : rawT μ α=∑ t:TPairIndex,TPairLetter μ α t := by
  rw [rawT_basis_sum]
  simp [TPairLetter,Fintype.sum_prod_type]

theorem Tpair_monoid_read (x : Fin 2→R4) (p q : LowPlane) (a b : Fin 4) (c d : Fin 3) :
    wickWord x ![currentPairMonoid p a c,currentPairMonoid q b d] =
      if c=d then curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 (x 0-x 1)*
        spinorKernel a b (x 0-x 1) else 0 := by
  simp only [wickWord,currentPairMonoid,List.ofFn_succ,List.ofFn_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,FreeMonoid.toList_ofList,
    List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_assoc,
    List.cons_append,List.nil_append,List.length_cons,List.length_nil]
  exact old_current_pair_recurrence x _ _ _ _ _ _ c d

theorem actual_free_T_point (x y : E4) (μ l α β : Fin 4) :
    pointRaw (![x,y]) (![rawT μ α,rawT l β]) =
      oldTkernel (oldCoords (x-y)) μ l α β := by
  unfold pointRaw
  have h (i : Fin 2) : LinearJets.RadialRaw.expand (![rawT μ α,rawT l β] i)=
      ![rawT μ α,rawT l β] i := by
    fin_cases i <;> exact radial_expand_rawT _ _
  simp_rw [h]
  rw [rawMoment_eq_universal,rawT_finite_basis,rawT_finite_basis,bilinear_raw_sum]
  simp only [TPairLetter,bilinear_raw_smul,rawMoment_basis,Tpair_monoid_read]
  change (∑ s:TPairIndex,∑ t:TPairIndex,_) = _
  rw [← planeT_eq_full]
  unfold planeTkernel
  simp only [Fintype.sum_prod_type,←oldCoords_sub]
  -- color diagonal c=d produces exactly one contribution per c
  simp_rw [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp [Fin.sum_univ_three,Finset.sum_comm,mul_assoc,mul_comm,mul_left_comm,
    Finset.mul_sum,Finset.sum_mul]
  ring

end
end ChargeCalibration

#print axioms ChargeCalibration.actual_free_T_point
