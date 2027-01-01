import B7ActualOldOriginalAPMasslessContactZero432

/-! A finite complex space with a conjugate-linear square-minus-one map
has even complex dimension. The determinant proof uses an arbitrary
actual finite basis, no spectral diagonalizability assumption. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open scoped Matrix BigOperators

theorem even_finrank_of_anti_square {V:Type*}[AddCommGroup V][Module ℂ V][FiniteDimensional ℂ V]
    (J:V→ₛₗ[starRingEnd ℂ] V)(h:∀v,J (J v)= -v):
    Even (Module.finrank ℂ V):=by
  classical
  let k:=Module.finrank ℂ V
  let b:=Module.finBasis ℂ V
  let B:Matrix (Fin k) (Fin k) ℂ:=fun i j=>b.repr (J (b j)) i
  have hJ (v:V):J v=∑j:Fin k,star (b.repr v j) • J (b j):=by
    conv_lhs => rw [←b.sum_repr v]
    simp only [map_sum,LinearMap.map_smulₛₗ]
    rfl
  have hB:B*(B.map star) = -(1:Matrix (Fin k) (Fin k) ℂ):=by
    ext i j
    have hj:=congrArg (fun v:V=>b.repr v i) (h (b j))
    rw [hJ (J (b j))] at hj
    simp only [map_sum,Finsupp.finset_sum_apply,map_smul,Finsupp.smul_apply,smul_eq_mul,map_neg,Finsupp.neg_apply,
      Module.Basis.repr_self,Finsupp.single_apply] at hj
    simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.neg_apply,Matrix.one_apply,B]
    simp_rw [mul_comm (b.repr (J (b _)) i) _]
    simpa [eq_comm] using hj
  have hd:=congrArg Matrix.det hB
  rw [Matrix.det_mul,Matrix.det_neg,Matrix.det_one,mul_one,Fintype.card_fin] at hd
  have hdmap:(B.map star).det=star B.det:=by
    exact (RingHom.map_det (starRingEnd ℂ) B).symm
  rw [hdmap] at hd
  by_contra he
  have ho:Odd k:=Nat.not_even_iff_odd.mp he
  rw [ho.neg_pow] at hd
  have hreal:=congrArg Complex.re hd
  norm_num at hreal
  nlinarith [sq_nonneg B.det.re,sq_nonneg B.det.im]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.even_finrank_of_anti_square
