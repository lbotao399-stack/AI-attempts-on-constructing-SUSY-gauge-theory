import NativePairIsometry

/-! Same literal ordered native word and endcap applied to the two
scalar-extracted finite kets. Guarded normalization, no configurationwise
division by vanishing vacuum or an inferred fit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace Step18Aux.Heat
open TwistedVacuum Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
variable {J:Type} [Fintype J] [DecidableEq J]

def nativeRead (r:PairState J) (A:Mat (PairState J)) : NativeKet J→L[ℂ]ℂ :=
  (innerSL ℂ ((EuclideanSpace.basisFun (PairState J) ℂ) r)).comp
    (Matrix.toEuclideanLin A).toContinuousLinearMap

theorem nativeRead_apply (r:PairState J) (A:Mat (PairState J)) (x:NativeKet J) :
    nativeRead r A x=(A*ᵥ x) r := by
  unfold nativeRead
  simp [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]

/-- Mass/endcap operator B may be arbitrary (acts first, then the ordered word); the word list is the literal
native CAR ordered product, not just a number with assumed covariance. -/
def nativeWordRead (r:PairState J) (B:Mat (PairState J))
    (w:List (TwistedVacuum.Letter (PairBit J))) : NativeKet J→L[ℂ]ℂ :=
  nativeRead r (word (bitFermions r) w*B)

theorem nativeRead_difference (r:PairState J) (A:Mat (PairState J))
    (lam:J→ℝ) {u:ℝ} (hu:0≤u)
    (hg:∀ j,(1/2:ℝ)≤|lam j|) :
    ‖nativeRead r A (nativeExtracted lam u)-nativeRead r A (nativeOccupied lam)‖ ≤
      ‖nativeRead r A‖*(Real.exp ((Fintype.card J:ℝ)*Real.exp (-u))-1) := by
  rw [←map_sub]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [native_norm_exact]
  have hh:=exponential_paired_error lam hu hg
  rw [show -2*u*(1/2:ℝ) = -u by ring] at hh
  exact hh

/-- Algebraic normalized-read bound with positive verified lower bounds
on both denominators. Applies to global integrated complex entries as
well as a finite pointwise read only if a denominator bound is supplied. -/
theorem guarded_ratio {a b c d:ℂ} {ε η C τ:ℝ}
    (ht:0<τ) (hb:τ≤‖b‖) (hd:τ≤‖d‖)
    (he:‖a-c‖≤ε) (hh:‖b-d‖≤η) (hc:‖c‖≤C) :
    ‖a/b-c/d‖≤ε/τ + C*η/τ^2 := by
  have hb0 : b≠0 := by
    intro h; simp [h] at hb; linarith
  have hd0 : d≠0 := by
    intro h; simp [h] at hd; linarith
  have hE:0≤ε := (norm_nonneg _).trans he
  have hH:0≤η := (norm_nonneg _).trans hh
  have hC:0≤C := (norm_nonneg _).trans hc
  have hsplit : a/b-c/d = (a-c)/b+c*(d-b)/(b*d) := by
    field_simp
    ring
  rw [hsplit]
  calc
    _ ≤ ‖(a-c)/b‖+‖c*(d-b)/(b*d)‖ := norm_add_le _ _
    _ = ‖a-c‖/‖b‖+‖c‖*‖b-d‖/(‖b‖*‖d‖) := by
      simp [norm_sub_rev]
    _ ≤ _ := by
      apply add_le_add
      · exact (div_le_div_of_nonneg_right he (norm_nonneg _)).trans
          (div_le_div_of_nonneg_left hE ht hb)
      · have hp:τ^2≤‖b‖*‖d‖ := by
          rw [pow_two]
          exact mul_le_mul hb hd ht.le (norm_nonneg _)
        exact (div_le_div_of_nonneg_right (mul_le_mul hc hh (norm_nonneg _) hC)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
          (div_le_div_of_nonneg_left (mul_nonneg hC hH) (by positivity) hp)

/-- Once both ACTUAL global-normalization entries are bounded below, a
same-read finite numerator/denominator error yields the guarded ratio.
No claim that the physical fit supplies this lower bound. -/
theorem normalized_native_read (r:PairState J) (A B:Mat (PairState J))
    (lam:J→ℝ) {u τ:ℝ} (hu:0≤u) (hg:∀ j,(1/2:ℝ)≤|lam j|)
    (ht:0<τ)
    (hX:τ≤‖nativeRead r B (nativeExtracted lam u)‖)
    (hY:τ≤‖nativeRead r B (nativeOccupied lam)‖) :
    let E := Real.exp ((Fintype.card J:ℝ)*Real.exp (-u))-1
    ‖nativeRead r A (nativeExtracted lam u)/nativeRead r B (nativeExtracted lam u)-
      nativeRead r A (nativeOccupied lam)/nativeRead r B (nativeOccupied lam)‖≤
      (‖nativeRead r A‖*E)/τ + ‖nativeRead r A‖*(‖nativeRead r B‖*E)/τ^2 := by
  dsimp only
  apply guarded_ratio ht hX hY (nativeRead_difference r A lam hu hg)
    (nativeRead_difference r B lam hu hg)
  have hh: ‖nativeOccupied lam‖=1:=native_occupied_unit lam
  simpa [hh] using (nativeRead r A).le_opNorm (nativeOccupied lam)

#print axioms nativeRead_apply
#print axioms nativeRead_difference
#print axioms guarded_ratio
#print axioms normalized_native_read
end Step18Aux.Heat
