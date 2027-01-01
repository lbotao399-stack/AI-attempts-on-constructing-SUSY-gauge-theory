import B7ActualOldOriginalPfTwoWordWick432

/-! Literal original ordered slot and physical positive-mass Majorana
operators: actual two-word Berezin source / own vacuum = g^T M^-1 f.
Not an arbitrary finite matrix model, no m=0 nonzero assumption. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2VacuumSign XuGap.ActualU2AdmittedSkew XuGap.ActualU2ChargeOrientation
open LatticeGap Recon.Flux B7ActualOldPhysicalColorGauge
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem actual_charge_isUnit:IsUnit (charge:Op n):=by
  apply isUnit_iff_exists_inv'.mpr
  exact ⟨star (charge:Op n),actual_charge_unitary⟩

theorem actual_A_majorana_isUnit (β m:ℝ)(U:Config n)(h:gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):IsUnit (majoranaMatrix U m):=
  actual_charge_isUnit.mul (actual_A_massive_inverse β m U h hm hm1).1

theorem actual_P_majorana_isUnit (β m:ℝ)(U:Config n)(h:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):IsUnit (Magnetic.majorana U m):=
  actual_charge_isUnit.mul (actual_P_massive_inverse β m U h hm hm1).1

theorem actual_orderedMatrix_one:orderedMatrix (1:Op n)=1:=by
  ext i j
  simp [orderedMatrix,Matrix.one_apply]

theorem actual_orderedMatrix_isUnit (A:Op n)(hu:IsUnit A):IsUnit (orderedMatrix A):=by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  change IsUnit (Matrix.reindex (slotOrder n) (slotOrder n) A).det
  rw [Matrix.det_reindex_self]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hu

theorem actual_orderedMatrix_inv (A:Op n)(hu:IsUnit A):(orderedMatrix A)⁻¹=orderedMatrix A⁻¹:=by
  apply Matrix.inv_eq_left_inv
  rw [←ordered_mul,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),actual_orderedMatrix_one]

theorem actual_ordered_dot (A:Op n)(hu:IsUnit A)(f g:Slot n→ℂ):
    (fun i=>(g ((slotOrder n).symm i)))⬝ᵥ((orderedMatrix A)⁻¹*ᵥfun i=>f ((slotOrder n).symm i))=
      g⬝ᵥ(A⁻¹*ᵥf):=by
  rw [actual_orderedMatrix_inv A hu,←actual_ordered_mulVec]
  unfold dotProduct
  exact Equiv.sum_comp (slotOrder n).symm (fun x : Slot n => g x * (A⁻¹*ᵥf) x)

theorem actual_ordered_fieldWord_two (A:Op n)(hs:Aᵀ= -A)(hu:IsUnit A)(f g:Slot n→ℂ):
    orderedWord (slotCount n) 2 (orderedMatrix A) (fun j i=> (![f,g] : Fin 2→Slot n→ℂ) j ((slotOrder n).symm i))=
      (g⬝ᵥ(A⁻¹*ᵥf))*pfaffianOrdered (slotCount n) (orderedMatrix A):=by
  have hp:0<slotCount n:=by
    have hn:0<n:=Nat.pos_of_ne_zero (NeZero.ne n)
    unfold slotCount
    positivity
  have hsk:(orderedMatrix A)ᵀ= -orderedMatrix A:=by
    rw [←ordered_transpose,hs];rfl
  have hh:=actual_ordered_two_inverse_even (slotCount n) (slotCount_even n) hp (orderedMatrix A) hsk (actual_orderedMatrix_isUnit A hu)
    (fun i=>f ((slotOrder n).symm i)) (fun i=>g ((slotOrder n).symm i))
  have he:(fun j i=> (![f,g] : Fin 2→Slot n→ℂ) j ((slotOrder n).symm i))=
    ![(fun i=>f ((slotOrder n).symm i)),(fun i=>g ((slotOrder n).symm i))]:=by
    funext j i;fin_cases j <;> rfl
  rw [he,hh,actual_ordered_dot A hu f g]

theorem actual_A_fieldWord_two_Wick (g0:Geometry)(β m:ℝ)(U:Config g0.n)(h:gaugeDensity β U≠0)
    (hm:0<m)(hm1:m≤1)(f g:Slot g0.n→ℂ):
    fieldWord U m 2 ![f,g]/vacuum U m=g⬝ᵥ((majoranaMatrix U m)⁻¹*ᵥf):=by
  have hu:=actual_A_majorana_isUnit β m U h hm hm1
  have hs:=actual_majorana_skew β U h m
  have hv:vacuum U m≠0:=by
    have hp:=actual_pointwise_massive_positive g0 β U h m hm hm1
    intro hz;rw [hz,Complex.zero_re] at hp;exact (lt_irrefl _ hp)
  unfold fieldWord
  rw [actual_ordered_fieldWord_two _ hs hu f g]
  change (g⬝ᵥ((majoranaMatrix U m)⁻¹*ᵥf))*vacuum U m/vacuum U m=_
  exact mul_div_cancel_right₀ _ hv

theorem actual_P_fieldWord_two_Wick (g0:Geometry)(β m:ℝ)(U:Config g0.n)(h:Magnetic.gaugeDensity β U≠0)
    (hm:0<m)(hm1:m≤1)(f g:Slot g0.n→ℂ):
    Magnetic.fieldWord U m 2 ![f,g]/Magnetic.berezin U m 1=g⬝ᵥ((Magnetic.majorana U m)⁻¹*ᵥf):=by
  have hu:=actual_P_majorana_isUnit β m U h hm hm1
  have hs:=MagneticVacuum.skew_at h m
  have hv:Magnetic.berezin U m 1≠0:=by
    have hp:=actual_P_pointwise_massive_positive g0 β m U h hm hm1
    intro hz;rw [hz,Complex.zero_re] at hp;exact (lt_irrefl _ hp)
  unfold Magnetic.fieldWord
  rw [actual_ordered_fieldWord_two _ hs hu f g]
  rw [actual_P_empty_eq_vac] at hv ⊢
  change (g⬝ᵥ((Magnetic.majorana U m)⁻¹*ᵥf))*vac U m/vac U m=_
  exact mul_div_cancel_right₀ _ hv
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_fieldWord_two_Wick
#print axioms B7ActualOldOriginalObsGauge.actual_P_fieldWord_two_Wick
