import B7ActualOldOriginalPfVacDet432

/-! A k-dimensional actual massless kernel gives a factor m^k in the
positive-mass determinant norm. Algebraic eigenvalue multiplicity, not
a normality assumption, controls the exact finite determinant. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 Polynomial
open scoped Matrix Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem det_root_mass_bound (s:Multiset ℂ)(m:ℝ)(hm:0≤m)(hm1:m≤1)
    (h:∀z∈s,‖z‖≤1):‖s.prod‖≤m^(s.count (m:ℂ)):=by
  classical
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons z s ih=>
    have hz:=h z (Multiset.mem_cons_self _ _)
    have hrest:∀w∈s,‖w‖≤1:=fun w hw=>h w (Multiset.mem_cons_of_mem hw)
    simp only [Multiset.prod_cons,norm_mul]
    by_cases he:z=(m:ℂ)
    · subst z
      rw [Multiset.count_cons_self,pow_succ',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm]
      exact mul_le_mul_of_nonneg_left (ih hrest) hm
    · rw [Multiset.count_cons_of_ne (Ne.symm he)]
      exact (mul_le_mul hz (ih hrest) (norm_nonneg _) (by norm_num : 0≤(1:ℝ))).trans_eq (one_mul _)

theorem actual_massless_kernel_det_bound (D M:Op n)(m:ℝ)(k:ℕ)(hm:0≤m)(hm1:m≤1)
    (hM:M=(m:ℂ) • (1:Op n)+((1-m:ℝ):ℂ) • D)(hMn:‖M‖≤1)
    (hk:k≤Module.finrank ℂ (LinearMap.ker D.mulVecLin)):
    ‖M.det‖≤m^k:=by
  classical
  have hsub:LinearMap.ker D.mulVecLin≤Module.End.eigenspace M.mulVecLin (m:ℂ):=by
    intro v hv
    rw [LinearMap.mem_ker] at hv
    rw [Module.End.mem_eigenspace_iff]
    change M*ᵥv=(m:ℂ) • v
    rw [hM,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
    change D*ᵥv=0 at hv
    rw [hv,smul_zero,add_zero]
  have hd:=hk.trans ((Submodule.finrank_mono hsub).trans (LinearMap.finrank_eigenspace_le M.mulVecLin (m:ℂ)))
  rw [Matrix.charpoly_mulVecLin,←Polynomial.count_roots] at hd
  have hs:∀z∈M.charpoly.roots,‖z‖≤1:=fun z hz=>
    (spectrum.norm_le_norm_of_mem (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      ((Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp hz))).trans hMn
  rw [Matrix.det_eq_prod_roots_charpoly]
  exact (det_root_mass_bound M.charpoly.roots m hm hm1 hs).trans (pow_le_pow_of_le_one hm hm1 hd)
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_massless_kernel_det_bound
