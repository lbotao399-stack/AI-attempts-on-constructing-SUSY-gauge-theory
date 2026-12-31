import ActualOrdinaryX0ResidueFullModeRebind432

/-! Exact actual fixed reciprocal alias transform U0. Its real
Parseval normalization L^4 is the single physical cell counting
factor. It does not vary with complex external momentum. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualAliasPhysicalZeroPhaseNorm432 (L:ℕ)(l r:HistAlias L):
    ‖actualAliasPhysicalPhase432 L 0 l r‖=1:=by
  unfold actualAliasPhysicalPhase432 histAliasMomentum
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,Complex.div_natCast_im]

theorem actualAliasPhysicalZeroPhaseStar432 (L:ℕ)(l r:HistAlias L):
    star (actualAliasPhysicalPhase432 L 0 l r)=
      (actualAliasPhysicalPhase432 L 0 l r)⁻¹:=by
  let w:=actualAliasPhysicalPhase432 L 0 l r
  have hw:‖w‖=1:=actualAliasPhysicalZeroPhaseNorm432 L l r
  have hw0:w≠0:=Complex.exp_ne_zero _
  apply (mul_left_cancel₀ hw0)
  rw [Complex.mul_conj,mul_inv_cancel₀ hw0,Complex.normSq_eq_norm_sq,hw]
  norm_num

theorem actualPhysicalResidueParseval432 (L:ℕ)(hL:0<L)(a:HistAlias L→ℂ):
    (∑r:HistAlias L,‖actualPhysicalResidueSynthesis432 L 0 a r‖^2)=
      (L:ℝ)^4*(∑l:HistAlias L,‖a l‖^2):=by
  let P:=actualAliasPhysicalPhase432 L 0
  let U:=actualPhysicalResidueSynthesis432 L 0 a
  have hComplex:(∑r:HistAlias L,U r*star (U r))=
      (L:ℂ)^4*(∑l:HistAlias L,a l*star (a l)):=by
    unfold U actualPhysicalResidueSynthesis432
    simp_rw [map_sum,map_mul,actualAliasPhysicalZeroPhaseStar432,
      Finset.mul_sum,Finset.sum_mul]
    have hre:(∑r:HistAlias L,∑l:HistAlias L,∑b:HistAlias L,
      P l r*a l*((P b r)⁻¹*star (a b)))=
      ∑l:HistAlias L,∑b:HistAlias L,
        (∑r:HistAlias L,P l r*(P b r)⁻¹)*(a l*star (a b)):=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring
    change (∑r:HistAlias L,∑l:HistAlias L,∑b:HistAlias L,
      P l r*a l*((P b r)⁻¹*star (a b)))=_
    rw [hre]
    unfold P
    simp_rw [actualAliasPhysicalOrthogonality432 L hL 0,ite_mul,zero_mul]
    simp [Finset.mul_sum]
  have h:=congrArg Complex.re hComplex
  simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  simpa [Complex.mul_re] using h

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualPhysicalResidueParseval432
