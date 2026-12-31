import ActualFirstWindowDeterminantNumericalRole432
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Actual local A versus same-tag Ahat paired determinant
entry. Different window dimensions allowed. Interval spectral
diagonal bounds give one common integrable u^-2 envelope;
complete all-three-color physical block grouped once.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open MeasureTheory Set
open XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix

theorem actualOwnerShiftedInvSquareIntegral432 (m:ℝ)(hm:0<m):
    IntegrableOn (fun u:ℝ=>(u+m)^(-2:ℝ)) (Ioi 0) ∧
    (∫u in Ioi (0:ℝ),(u+m)^(-2:ℝ))=m⁻¹:=by
  let E:=Homeomorph.addRight m
  have hE:MeasurePreserving E volume volume:=measurePreserving_add_right volume m
  have hSet:E ⁻¹' Ioi m=Ioi (0:ℝ):=by
    ext u
    simp [E]
  have hInt:=integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hm
  have hVal:=integral_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hm
  have hInt':IntegrableOn (fun u:ℝ=>(u+m)^(-2:ℝ)) (Ioi 0):=by
    have hh:=(hE.restrict_preimage_emb E.measurableEmbedding (Ioi m)).integrable_comp_emb
      E.measurableEmbedding (g:=fun u:ℝ=>u^(-2:ℝ))
    rw [hSet] at hh
    exact hh.mpr hInt
  refine ⟨hInt',?_⟩
  have hh:=hE.setIntegral_preimage_emb E.measurableEmbedding (fun u:ℝ=>u^(-2:ℝ)) (Ioi m)
  rw [hSet] at hh
  change (∫u in Ioi (0:ℝ),(u+m)^(-2:ℝ))=m⁻¹
  rw [hh,hVal]
  norm_num [Real.rpow_neg hm.le]

/-- Fixed-L spectral interval pays the nonlinear local paired log
value on arbitrary true selected shapes. Only the actual two
local diagonal entries have to be in the common interval. -/
theorem actualOwnerWindowPairedLocalLogCap432
    {G:Type}[Fintype G][DecidableEq G]
    (A Aflat:Matrix G G ℝ)(O Oflat:NativeWindowRoster G)(i:G)
    (m M:ℝ)(hm:0<m)(hM:m≤M)
    (hA:∀u:ℝ,0≤u→(M+u)⁻¹≤actualRtilde A O u i i ∧
      actualRtilde A O u i i≤(m+u)⁻¹)
    (hF:∀u:ℝ,0≤u→(M+u)⁻¹≤actualRtilde Aflat Oflat u i i ∧
      actualRtilde Aflat Oflat u i i≤(m+u)⁻¹):
    |actualFirstWindowPairedLocalLog432 A Aflat O Oflat i|≤M/(2*m):=by
  obtain ⟨hInt,hVal⟩:=actualOwnerShiftedInvSquareIntegral432 m hm
  have hbound (u:ℝ)(hu:0<u):
      ‖actualRtilde Aflat Oflat u i i-actualRtilde A O u i i‖≤M*(u+m)^(-2:ℝ):=by
    have ha:=hA u hu.le
    have hf:=hF u hu.le
    have h1:0<m+u:=by linarith
    have h2:0<M+u:=by linarith
    rw [Real.norm_eq_abs]
    apply le_trans (abs_le.mpr ⟨by linarith,by linarith⟩ :
      |actualRtilde Aflat Oflat u i i-actualRtilde A O u i i|≤(m+u)⁻¹-(M+u)⁻¹)
    rw [show (m+u)⁻¹-(M+u)⁻¹=(M-m)/((m+u)*(M+u)) by
      field_simp [h1.ne',h2.ne']; ring]
    rw [Real.rpow_neg (by positivity),Real.rpow_two,add_comm u m]
    calc
      _≤M/((m+u)*(M+u)):=div_le_div_of_nonneg_right (by linarith) (by positivity)
      _≤M*((m+u)^2)⁻¹:=by
        rw [←div_eq_mul_inv]
        apply div_le_div_of_nonneg_left (by linarith) (by positivity)
        nlinarith
  have hcap:‖∫u in Ioi (0:ℝ),actualRtilde Aflat Oflat u i i-
      actualRtilde A O u i i‖≤M/m:=by
    have h:=norm_integral_le_of_norm_le (hInt.const_mul M)
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu=>hbound u hu))
    simpa [integral_const_mul,hVal,div_eq_mul_inv] using h
  unfold actualFirstWindowPairedLocalLog432
  rw [abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤1/2)]
  have hh:=mul_le_mul_of_nonneg_left hcap (by norm_num:(0:ℝ)≤1/2)
  rw [Real.norm_eq_abs] at hh
  convert hh using 1 <;> ring

/-- The mandatory determinant scalar is the exponent, i.e. negative
of this complete negative-log localPair. Either sign is covered. -/
theorem actualOwnerPhysicalPairedLocalLogCap432
    {E:Type}[Fintype E][DecidableEq E]
    (A Aflat:Matrix (E×Fin 3) (E×Fin 3) ℝ)
    (O Oflat:NativeWindowRoster (E×Fin 3))(e:E)
    (m M:ℝ)(hm:0<m)(hM:m≤M)
    (hA:∀c u,0≤u→(M+u)⁻¹≤actualRtilde A O u (e,c) (e,c) ∧
      actualRtilde A O u (e,c) (e,c)≤(m+u)⁻¹)
    (hF:∀c u,0≤u→(M+u)⁻¹≤actualRtilde Aflat Oflat u (e,c) (e,c) ∧
      actualRtilde Aflat Oflat u (e,c) (e,c)≤(m+u)⁻¹):
    ((-actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.localPair e):ℝ):ℂ).re≤
      3*M/(2*m):=by
  simp only [Complex.ofReal_re,actualFirstPhysicalDeterminantNegativeLog432]
  calc
    _≤∑c:Fin 3,|actualFirstWindowPairedLocalLog432 A Aflat O Oflat (e,c)|:=by
      rw [←Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (fun c _=>neg_le_abs _)
    _≤∑c:Fin 3,M/(2*m):=Finset.sum_le_sum (fun c _=>
      actualOwnerWindowPairedLocalLogCap432 A Aflat O Oflat (e,c) m M hm hM (hA c) (hF c))
    _=_:=by simp; ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOwnerPhysicalPairedLocalLogCap432
