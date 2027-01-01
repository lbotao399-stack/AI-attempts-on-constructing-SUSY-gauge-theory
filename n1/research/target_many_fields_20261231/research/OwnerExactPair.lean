import Paper.Bilinear
import ActualPairContact

/-! Re-expose the degree-two identity inside the exact owner proof of
`Paper.fiber_bilinear`, using the original proven constituent lemmas. Here the
auxiliary Gaussian factor is NAMED, so its equality to the vacuum factor is
mechanically visible, rather than inferred from two opaque existentials.
The original charge/λ basis and the complete physical fine gauge law are
those of the previously verified ActualPairContact. No occupied-ket identity
or marked recurrence is presumed. -/
namespace Step17Source.Occupied.Exact
open Paper Matrix Complex MeasureTheory Step17Source.Bilinear
open scoped ComplexOrder
noncomputable section

/-- The actual named κ used in both original owner proof bodies. -/
def auxiliaryScale (N : ℕ+) : ℂ :=
  Paper.body (Paper.partialIntegral (Paper.subst Paper.first
    (Paper.gaussianOn (-Paper.onSpin (N:=N) Paper.chargeConj))))

theorem auxiliaryScale_ne (N : ℕ+) : auxiliaryScale N ≠ 0 :=
  Paper.gaussian_ne (Paper.field_unit (N:=N)) Paper.charge_transpose

/-- The original proof's internal pair lemma, now exposed with the same
explicit witness as its vacuum. Existing owner `pair_average`,
`second_integral`, and change-of-variables lemmas do the work. -/
theorem actualFiber_pair {N : ℕ+} (cut : Paper.Lattice N) (V : Paper.GaugeField N)
    (p q : Paper.Component N) :
    Paper.fiber cut V (Paper.gluino p * Paper.gluino q) =
      auxiliaryScale N * (Paper.berezin (Paper.gaussian (Paper.onSpin Paper.chargeConj * Paper.overlap cut V) *
        (Paper.gluino p * Paper.gluino q)) + Paper.onSpin (N:=N) Paper.chargeConj q p *
        Paper.berezin (Paper.gaussian (Paper.onSpin Paper.chargeConj * Paper.overlap cut V))) := by
  set B := Paper.onSpin (N:=N) Paper.chargeConj * Paper.overlap cut V
  have f : ∀ r : Paper.Component N, Paper.subst Paper.shear (Paper.subst Paper.first (Paper.gluino r)) =
      Paper.gen (Sum.inl r) + Paper.gen (Sum.inr r) := fun r => by
    change Paper.subst Paper.shear (Paper.subst Paper.first (Paper.gen r)) = _
    rw [Paper.subst_comp,Paper.subst_gen]
    simp [Paper.shear,Paper.first,fromCols_mul_fromBlocks,Matrix.one_apply]
  have k := Paper.berezin_change (Paper.shear_kernel cut V) Paper.shear_det
    (Paper.subst Paper.first (Paper.gluino p*Paper.gluino q))
  have m : Paper.subst Paper.shear (Paper.subst Paper.first (Paper.gluino p*Paper.gluino q)) =
      (Paper.gen (Sum.inl p)+Paper.gen (Sum.inr p))*(Paper.gen (Sum.inl q)+Paper.gen (Sum.inr q)) := by
    rw [map_mul,map_mul,f,f]
  rw [Paper.fiber_apply,← k,m,Paper.pair_average Paper.charge_transpose Paper.field_square]
  have s2 : ∀ r : Paper.Component N, (Paper.gen (Sum.inr r) : Paper.Grass (Paper.Component N ⊕ Paper.Component N)) =
      Paper.subst Paper.second (Paper.gen r) := fun r => by
    rw [Paper.subst_gen]; simp [Paper.second,Matrix.one_apply]
  have i1 := Paper.second_integral (-Paper.onSpin (N:=N) Paper.chargeConj) B (Paper.gen p*Paper.gen q)
  have i2 := Paper.second_integral (-Paper.onSpin (N:=N) Paper.chargeConj) B 1
  rw [map_one,mul_one,mul_one] at i2
  rw [s2,s2,← map_mul,i1,i2]
  change auxiliaryScale N * Paper.berezin (Paper.gaussian B*(Paper.gluino p*Paper.gluino q)) +
    _ * (auxiliaryScale N * Paper.berezin (Paper.gaussian B)) = _
  ring

/-- The identical κ in the exact vacuum follows from the owner's raw average
and its unit theorem, without an independent existential choice. -/
theorem actualFiber_vacuum {N : ℕ+} (cut : Paper.Lattice N) (V : Paper.GaugeField N) :
    Paper.fiber cut V (1 : Paper.Grassmann N) = auxiliaryScale N *
      Paper.berezin (Paper.gaussian (Paper.onSpin Paper.chargeConj * Paper.overlap cut V)) := by
  rw [Paper.fiber_raw,Paper.raw_one,mul_smul_comm,mul_one,map_smul,smul_eq_mul]
  rfl

/-- The target-convention polynomial of the owner's two-slot auxiliary average. -/
def targetPairWithContact {N : ℕ+} (p q : Paper.Component N) : Paper.Grassmann N :=
  Paper.gluino p * Paper.gluino q + Paper.onSpin (N:=N) Paper.chargeConj q p • 1

theorem actualFiber_pairPolynomial {N : ℕ+} (cut : Paper.Lattice N) (V : Paper.GaugeField N)
    (p q : Paper.Component N) :
    Paper.fiber cut V (Paper.gluino p*Paper.gluino q) = auxiliaryScale N *
      Paper.berezin (Paper.gaussian (Paper.onSpin Paper.chargeConj*Paper.overlap cut V) * targetPairWithContact p q) := by
  rw [actualFiber_pair]
  have h : Paper.berezin (Paper.gaussian (Paper.onSpin Paper.chargeConj*Paper.overlap cut V) * targetPairWithContact p q) =
      Paper.berezin (Paper.gaussian (Paper.onSpin Paper.chargeConj*Paper.overlap cut V)*(Paper.gluino p*Paper.gluino q)) +
      Paper.onSpin (N:=N) Paper.chargeConj q p * Paper.berezin (Paper.gaussian (Paper.onSpin Paper.chargeConj*Paper.overlap cut V)) := by
    unfold targetPairWithContact
    rw [mul_add,mul_smul_comm,mul_one,map_add,map_smul,smul_eq_mul]
  rw [h]

/-- The exact two-slot phase under λ_t=iλ_o, including the contact. Keeping
this minus sign is essential: it cancels the charge matrix convention change. -/
theorem phaseMap_targetPair {N : ℕ+} (p q : Paper.Component N) :
    phaseMap N (targetPairWithContact p q) = -pairWithContact p q := by
  simp only [targetPairWithContact, pairWithContact, pairContact, originalCharge_eq,
    Paper.spin_neg, Matrix.neg_apply, map_add, phaseMap_pair, map_smul, map_one, neg_smul, neg_add, neg_neg]

/-- Exact owner auxiliary pair in the actual original-basis target kernel.
`originalKernel` has the true fine links and opposite seam. The minus sign
comes from the two λ_t factors; it is not a Pfaffian convention guess. -/
theorem ownerPair_original {N : ℕ+} (U : Paper.GaugeField (N*2)) (p q : Paper.Component N) :
    Paper.fiber (fun _ => ((N.val/2 : ℕ):ZMod N.val)) (Paper.fermionLinks U)
      (Paper.gluino p*Paper.gluino q) = -(auxiliaryScale N *
        Paper.berezin (Paper.gaussian (originalKernel U)*pairWithContact p q)) := by
  rw [actualFiber_pairPolynomial]
  have h := berezin_phaseMap (Paper.gaussian (Paper.onSpin Paper.chargeConj *
    Paper.overlap (fun _ => ((N.val/2 : ℕ):ZMod N.val)) (Paper.fermionLinks U)) * targetPairWithContact p q)
  rw [map_mul,phaseMap_gaussian,← originalKernel_eq,phaseMap_targetPair,mul_neg,map_neg] at h
  rw [← h,mul_neg]

/-- Exact shared auxiliary factor in original-basis vacuum. -/
theorem ownerVacuum_original {N : ℕ+} (U : Paper.GaugeField (N*2)) :
    Paper.fiber (fun _ => ((N.val/2 : ℕ):ZMod N.val)) (Paper.fermionLinks U) (1:Paper.Grassmann N) =
      auxiliaryScale N * Paper.berezin (Paper.gaussian (originalKernel U)) := by
  rw [actualFiber_vacuum]
  have h := berezin_phaseMap (Paper.gaussian (Paper.onSpin Paper.chargeConj *
    Paper.overlap (fun _ => ((N.val/2 : ℕ):ZMod N.val)) (Paper.fermionLinks U)))
  rw [phaseMap_gaussian, ← originalKernel_eq] at h
  rw [h]

/-- Exact owner centered bilinear using the *same* κ as `ownerVacuum_original`.
The previous original-basis pair-contact identity fixes its literal −6. -/
theorem ownerBilinear_original {N : ℕ+} (U : Paper.GaugeField (N*2)) (x : Paper.Lattice N) (u : Bool) :
    Paper.fiber (fun _ => ((N.val/2 : ℕ):ZMod N.val)) (Paper.fermionLinks U) (Paper.plainBilinear x u) =
      auxiliaryScale N * Paper.berezin (Paper.gaussian (originalKernel U)*originalCenteredBilinear x u) := by
  rw [originalCenteredBilinear_pair]
  change Paper.fiber _ _ (∑ α, ∑ β, ∑ a : Fin 3,
    (Paper.chargeConj * chiralProjector u) α β • (Paper.gluino (x,α,a) * Paper.gluino (x,β,a))) = _
  have hC : Paper.chargeConj * chiralProjector u = -(originalCharge * chiralProjector u) := by
    rw [originalCharge_eq,neg_mul,neg_neg]
  rw [hC]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum,mul_smul_comm,ownerPair_original,Matrix.neg_apply]
  apply Finset.sum_congr rfl
  intro α hα
  apply Finset.sum_congr rfl
  intro β hβ
  apply Finset.sum_congr rfl
  intro a ha
  ring

/-- Owner auxiliary normalization on actual target fine gauge law. -/
def actualOwnerIntegral {N : ℕ+} (β : ℝ) (c : Paper.SU2 → ℝ)
    (F : Paper.GaugeField (N*2) → Paper.Grassmann N) : ℂ :=
  ∫ U, (Paper.wilsonWeight β c U:ℂ) * Paper.fiber
    (fun _ => ((N.val/2 : ℕ):ZMod N.val)) (Paper.fermionLinks U) (F U) ∂Paper.gaugeMeasure (N*2)

/-- Shared named κ in the integrated physical vacuum, with no pointwise division. -/
theorem actualOwnerVacuum {N : ℕ+} (β : ℝ) (c : Paper.SU2 → ℝ) :
    actualOwnerIntegral (N:=N) β c (fun _ => 1) = auxiliaryScale N *
      originalIntegral (N:=N) β c (fun _ => 1) := by
  unfold actualOwnerIntegral originalIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change (Paper.wilsonWeight β c U : ℂ) * Paper.fiber _ (Paper.fermionLinks U) (1:Paper.Grassmann N) =
    auxiliaryScale N * ((Paper.wilsonWeight β c U:ℂ) * Paper.berezin (Paper.gaussian (originalKernel U)*1))
  rw [ownerVacuum_original,mul_one]
  ring

/-- Shared named κ also multiplies the exact integrated degree-one source. -/
theorem actualOwnerBilinear {N : ℕ+} (β : ℝ) (c : Paper.SU2 → ℝ)
    (x : Paper.Lattice N) (u : Bool) :
    actualOwnerIntegral β c (fun _ => Paper.plainBilinear x u) = auxiliaryScale N *
      originalIntegral β c (fun _ => originalCenteredBilinear x u) := by
  unfold actualOwnerIntegral originalIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change (Paper.wilsonWeight β c U:ℂ) * Paper.fiber _ (Paper.fermionLinks U) (Paper.plainBilinear x u) =
    auxiliaryScale N * ((Paper.wilsonWeight β c U:ℂ) * Paper.berezin (Paper.gaussian (originalKernel U)*originalCenteredBilinear x u))
  rw [ownerBilinear_original]
  ring

/-- Exact normalized centered source, common κ cancels. Unlike the statement
with two opaque existential witnesses, there is NO residual scalar ratio. -/
theorem actualOwnerNormalizedBilinear {N : ℕ+} (β : ℝ) (c : Paper.SU2 → ℝ)
    (x : Paper.Lattice N) (u : Bool) :
    actualOwnerIntegral β c (fun _ => Paper.plainBilinear x u) /
      actualOwnerIntegral (N:=N) β c (fun _ => 1) =
      originalIntegral β c (fun _ => originalCenteredBilinear x u) /
        originalIntegral (N:=N) β c (fun _ => 1) := by
  rw [actualOwnerBilinear, actualOwnerVacuum, mul_div_mul_left _ _ (auxiliaryScale_ne N)]

/-- Same equality literally on Paper.Target normalized observable; no
normalization change unrelated to the physical target. -/
theorem actualOwnerNormalizedTarget {N : ℕ+} (β : ℝ) (c : Paper.SU2 → ℝ)
    (x : Paper.Lattice N) (u : Bool) :
    actualOwnerIntegral β c (fun _ => Paper.plainBilinear x u) /
      actualOwnerIntegral (N:=N) β c (fun _ => 1) =
      Paper.expectation β c (fun U => Paper.latticeField x U (.bilinear u)) := by
  rw [actualOwnerNormalizedBilinear, expectation_phaseMap]
  simp only [phaseMap_centeredBilinear]

/-- The exact owner's two-chiral row, with the SAME literal target Z. -/
def actualOwnerRow {N : ℕ+} (Z : Matrix Paper.Field Paper.Field ℂ)
    (x : Paper.Lattice N) (u : Bool) : Paper.Grassmann N :=
  ∑ v : Bool, Z (.bilinear u) (.bilinear v) • Paper.plainBilinear x v

/-- Owner row in the actual original-basis pair source, before integration. -/
theorem ownerRow_original {N : ℕ+} (U : Paper.GaugeField (N*2))
    (Z : Matrix Paper.Field Paper.Field ℂ) (x : Paper.Lattice N) (u : Bool) :
    Paper.fiber (fun _ => ((N.val/2 : ℕ):ZMod N.val)) (Paper.fermionLinks U) (actualOwnerRow Z x u) =
      auxiliaryScale N * Paper.berezin (Paper.gaussian (originalKernel U)*pairSourceRow Z x u) := by
  rw [pairSourceRow_eq]
  unfold actualOwnerRow originalRenormalizedBilinear
  simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum,mul_smul_comm,ownerBilinear_original]
  apply Finset.sum_congr rfl
  intro v hv
  ring

/-- Exact unnormalized actual row with the same κ as the vacuum. -/
theorem actualOwnerRowIntegral {N : ℕ+} (β : ℝ) (c : Paper.SU2 → ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) (x : Paper.Lattice N) (u : Bool) :
    actualOwnerIntegral β c (fun _ => actualOwnerRow Z x u) = auxiliaryScale N *
      originalIntegral β c (fun _ => pairSourceRow Z x u) := by
  unfold actualOwnerIntegral originalIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change (Paper.wilsonWeight β c U:ℂ) * Paper.fiber _ (Paper.fermionLinks U) (actualOwnerRow Z x u) =
    auxiliaryScale N * ((Paper.wilsonWeight β c U:ℂ) * Paper.berezin (Paper.gaussian (originalKernel U)*pairSourceRow Z x u))
  rw [ownerRow_original U Z x u]
  ring

/-- No residual scalar fit in the exact normalized pair row. -/
theorem actualOwnerNormalizedRow {N : ℕ+} (β : ℝ) (c : Paper.SU2 → ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) (x : Paper.Lattice N) (u : Bool) :
    actualOwnerIntegral β c (fun _ => actualOwnerRow Z x u) /
      actualOwnerIntegral (N:=N) β c (fun _ => 1) =
      originalIntegral β c (fun _ => pairSourceRow Z x u) /
        originalIntegral (N:=N) β c (fun _ => 1) := by
  rw [actualOwnerRowIntegral,actualOwnerVacuum,mul_div_mul_left _ _ (auxiliaryScale_ne N)]

/-- The owner's actual degree-one smeared row on the same physical spacing,
positions, gauge law and original Z. -/
def actualOwnerOnePoint {N : ℕ+} (a β : ℝ) (c : Paper.SU2 → ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) (u : Bool) (f : (Fin 1 → Paper.Space) → ℂ) : ℂ :=
  ∑ x : Fin 1 → Paper.Lattice N, (a:ℂ)^4 * f (fun j => Paper.position a (x j)) *
    (actualOwnerIntegral β c (fun _ => actualOwnerRow Z (x 0) u) /
      actualOwnerIntegral (N:=N) β c (fun _ => 1))

/-- Exact degree-one identification for both chiral fields of the literal
Target, no comparison to a differently fitted column. -/
theorem actualOwnerOnePoint_eq {N : ℕ+} (a β : ℝ) (c : Paper.SU2 → ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) (hZ : BilinearBlock Z) (u : Bool)
    (f : (Fin 1 → Paper.Space) → ℂ) :
    actualOwnerOnePoint (N:=N) a β c Z u f =
      Paper.latticeCorrelation (N:=N) a β c Z (fun _ : Fin 1 => .bilinear u) f := by
  rw [actual_bilinear_onePoint a β c Z hZ u f]
  unfold actualOwnerOnePoint
  apply Finset.sum_congr rfl
  intro x hx
  rw [actualOwnerNormalizedRow]

/-- Physical nonzero denominator criterion follows from the exact common κ
and earlier literal-basis vacuum equality. No pointwise D inverse. -/
theorem actualOwnerVacuum_ne {N : ℕ+} (β : ℝ) (c : Paper.SU2 → ℝ)
    (h : Paper.latticeIntegral (N:=N) β c (fun _ => 1) ≠ 0) :
    actualOwnerIntegral (N:=N) β c (fun _ => 1) ≠ 0 := by
  rw [actualOwnerVacuum, ← latticeVacuum_phaseMap]
  exact mul_ne_zero (auxiliaryScale_ne N) h


/-- Actual admitted literal target vacuum is nonzero by the existing owner's
orientation-fixed partition theorem and positive finite functional. -/
theorem actualTargetVacuum_nonzero {N : ℕ+} (β : ℝ) {c : Paper.SU2 → ℝ}
    (h : Paper.IsCutoff c) : Paper.latticeIntegral (N:=N) β c (fun _ => 1) ≠ 0 := by
  rw [Paper.partition_function β h]
  have hp := (Paper.finite_functional (Paper.opposite N) (Paper.wilsonFamily N β h)).2.2.2.1
  exact mul_ne_zero (ne_of_gt hp) Paper.mass_ne

/-- Thus both normalized source ratios are physically defined on every actual
admitted finite Target, not just equal as totalized Lean expressions. -/
theorem actualAdmittedVacua {N : ℕ+} (β : ℝ) {c : Paper.SU2 → ℝ}
    (h : Paper.IsCutoff c) :
    Paper.latticeIntegral (N:=N) β c (fun _ => 1) ≠ 0 ∧
    actualOwnerIntegral (N:=N) β c (fun _ => 1) ≠ 0 ∧
    originalIntegral (N:=N) β c (fun _ => 1) ≠ 0 := by
  have ht := actualTargetVacuum_nonzero (N:=N) β h
  refine ⟨ht, actualOwnerVacuum_ne β c ht, ?_⟩
  rwa [← latticeVacuum_phaseMap]

/-- The ACTUAL centered owner row lies in the −1 quarter phase block;
this is the appropriate typed source, not naive quarter rotation of the
raw corrected λ polynomial. -/
theorem ownerRow_quarter {N : ℕ+} (Z : Matrix Paper.Field Paper.Field ℂ)
    (x : Paper.Lattice N) (u : Bool) :
    Paper.subst (Matrix.diagonal Paper.quarter) (actualOwnerRow Z x u) = -(actualOwnerRow Z x u) := by
  unfold actualOwnerRow
  simp only [map_sum,map_smul,Paper.quarter_bilinear,smul_neg,Finset.sum_neg_distrib]

/-- An invariant neutral scalar reading annihilates precisely the actual
charged row; one must establish that the *physical* reading is invariant
before invoking this algebraic statement at an intermediate scale. -/
theorem invariantReading_ownerRow_zero {N : ℕ+} (L : Paper.Grassmann N →ₗ[ℂ] ℂ)
    (hL : ∀ A, L (Paper.subst (Matrix.diagonal Paper.quarter) A) = L A)
    (Z : Matrix Paper.Field Paper.Field ℂ) (x : Paper.Lattice N) (u : Bool) : L (actualOwnerRow Z x u) = 0 := by
  have h := hL (actualOwnerRow Z x u)
  rw [ownerRow_quarter,map_neg] at h
  linear_combination (-1/2:ℂ)*h

/-- The actual owner fiber is such an invariant reading on regular
index-multiple-four configurations, including zero overlaps. -/
theorem ownerFiber_row_zero {N : ℕ+} (cut : Paper.Lattice N) (V : Paper.GaugeField N)
    (hr : Paper.Regular V) {k : ℤ} (hk : Paper.latticeIndex cut V = 4*k)
    (Z : Matrix Paper.Field Paper.Field ℂ) (x : Paper.Lattice N) (u : Bool) :
    Paper.fiber cut V (actualOwnerRow Z x u) = 0 := by
  apply invariantReading_ownerRow_zero
  intro A
  have h := Paper.fiber_rotation cut V hr (Real.pi/2) A
  rw [Paper.site_quarter,hk] at h
  have he : Complex.exp (I*((Real.pi/2:ℝ):ℂ)*(4*k)) = 1 := by
    rw [show I*((Real.pi/2:ℝ):ℂ)*(4*k)=k*(2*Real.pi*I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [he,one_mul] at h
  exact h


#print axioms auxiliaryScale_ne
#print axioms actualFiber_pair
#print axioms actualFiber_vacuum
#print axioms actualFiber_pairPolynomial
#print axioms phaseMap_targetPair
#print axioms ownerPair_original
#print axioms ownerVacuum_original
#print axioms ownerBilinear_original
#print axioms actualOwnerVacuum
#print axioms actualOwnerBilinear
#print axioms actualOwnerNormalizedBilinear
#print axioms actualOwnerNormalizedTarget
#print axioms ownerRow_original
#print axioms actualOwnerRowIntegral
#print axioms actualOwnerNormalizedRow
#print axioms actualOwnerOnePoint_eq
#print axioms actualOwnerVacuum_ne
#print axioms actualTargetVacuum_nonzero
#print axioms actualAdmittedVacua
#print axioms ownerRow_quarter
#print axioms invariantReading_ownerRow_zero
#print axioms ownerFiber_row_zero
end
end Step17Source.Occupied.Exact
