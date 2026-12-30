import Paper.Target

/-!
# The original and literal Target charge conventions on the same finite source

Exact source pins: #2018 `doubled-target-occupied-ordered-startup-and-fine-source.md`
(the charge convention correction), `actual-centered-target-fixed-period-all-order-cutoff-limit.md`
blob `707829ca9354f462e1a03b47049e672b8c43136a`, §§1--2, and
`measure_and_chiral.md` original C matrix. This is an actual `Paper.Target`
change of exterior basis, not an assumed equality of two normalized source
hierarchies. In particular the entire Berezin polynomial is transformed, not
only the Pfaffian when invertible. The denominator is the actual integrated
vacuum. No fixed-period marked recurrence estimate is assumed or proved here.
-/
namespace Step17Source.Bilinear
open Paper Matrix Complex MeasureTheory
noncomputable section

/-- Literal C_o displayed in the original overlap source, in donor spin order. -/
def originalCharge : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,-1,0,0; 1,0,0,0; 0,0,0,1; 0,0,-1,0]

theorem originalCharge_eq : originalCharge = -Paper.chargeConj := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [originalCharge, Paper.chargeConj]

/-- λ_t = i λ_o on every actual site, chirality and colour component. -/
def phaseMap (N : ℕ+) : Paper.Grassmann N →ₐ[ℂ] Paper.Grassmann N :=
  ExteriorAlgebra.map (I • LinearMap.id)

@[simp] theorem phaseMap_gluino {N : ℕ+} (p : Paper.Component N) :
    phaseMap N (Paper.gluino p) = I • Paper.gluino p := by
  simp [phaseMap, Paper.gluino]

/-- The dimension is a multiple of four (indeed twelve times the site count). -/
theorem phase_dimension {N : ℕ+} : I ^ Fintype.card (Paper.Component N) = 1 := by
  rw [Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fin]
  rw [show Fintype.card (Paper.Lattice N) * (4*3) = 4*(Fintype.card (Paper.Lattice N)*3) by ring,
    pow_mul, I_pow_four, one_pow]

/-- This is the exact change-of-variables determinant on the actual Berezin
orientation. It is independent of rank, including every singular zero-mode
fiber, and is stronger than comparing just the vacuum Pfaffian. -/
theorem berezin_phaseMap {N : ℕ+} (A : Paper.Grassmann N) :
    Paper.berezin (phaseMap N A) = Paper.berezin A := by
  have h : (Paper.berezin (N:=N)).comp (phaseMap N).toLinearMap = Paper.berezin := by
    apply ExteriorAlgebra.lhom_ext
    intro k
    ext v
    change Paper.berezin (phaseMap N (ExteriorAlgebra.ιMulti ℂ k v)) =
      Paper.berezin (ExteriorAlgebra.ιMulti ℂ k v)
    rw [phaseMap, ExteriorAlgebra.map_apply_ιMulti]
    have hv : ((⇑(I • LinearMap.id : (Paper.Component N → ℂ) →ₗ[ℂ] (Paper.Component N → ℂ))) ∘ v) =
        fun i => I • v i := rfl
    rw [hv, (ExteriorAlgebra.ιMulti ℂ k).map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_smul, smul_eq_mul]
    by_cases hk : Fintype.card (Paper.Component N) = k
    · have hp : I^k = 1 := hk ▸ phase_dimension (N:=N)
      rw [hp,one_mul]
    · unfold Paper.berezin
      rw [ExteriorAlgebra.liftAlternating_apply_ιMulti, dif_neg hk]
      simp
  exact LinearMap.congr_fun h A

/-- Each quadratic monomial has its correct two factors of i. -/
theorem phaseMap_pair {N : ℕ+} (p q : Paper.Component N) :
    phaseMap N (Paper.gluino p * Paper.gluino q) = -(Paper.gluino p * Paper.gluino q) := by
  rw [map_mul, phaseMap_gluino, phaseMap_gluino, smul_mul_smul_comm]
  rw [show I*I = -1 by exact I_mul_I, neg_one_smul]

/-- Transformation of the exact finite Target Gaussian, including its identity
term. This is valid for any matrix, not just nonsingular overlap. -/
theorem phaseMap_gaussian {N : ℕ+} (M : Paper.FieldOp N) :
    phaseMap N (Paper.gaussian M) = Paper.gaussian (-M) := by
  unfold Paper.gaussian
  simp only [map_sum, map_smul, map_pow, phaseMap_pair, Matrix.neg_apply, smul_neg, neg_smul]

/-- Actual spin projector. -/
def chiralProjector (u : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • Paper.gammaFive)

/-- Original-convention microscopic bilinear: this is a concrete centered
polynomial in the SAME spin variable set, with the actual −6 retained. -/
def originalCenteredBilinear {N : ℕ+} (x : Paper.Lattice N) (u : Bool) : Paper.Grassmann N :=
  (∑ α, ∑ β, ∑ a : Fin 3,
    (originalCharge * chiralProjector u) α β • (Paper.gluino (x,α,a) * Paper.gluino (x,β,a))) - 6 • 1

/-- The actual centered Target field under λ_t=iλ_o. No replacement of the
contact by an expectation subtraction after normalization. -/
theorem phaseMap_centeredBilinear {N : ℕ+} (x : Paper.Lattice N)
    (U : Paper.GaugeField (N*2)) (u : Bool) :
    phaseMap N (Paper.latticeField x U (.bilinear u)) = originalCenteredBilinear x u := by
  unfold Paper.latticeField originalCenteredBilinear chiralProjector
  rw [originalCharge_eq, neg_mul]
  simp only [map_sum, map_sub, map_nsmul, map_one, map_smul, phaseMap_pair, Matrix.neg_apply,
    smul_neg, neg_smul]

/-- Same actual overlap, same fine link law, and same seam; only C convention. -/
def originalKernel {N : ℕ+} (U : Paper.GaugeField (N*2)) : Paper.FieldOp N :=
  Paper.onSpin originalCharge * Paper.overlap
    (fun _ => ((N.val/2 : ℕ) : ZMod N.val)) (Paper.fermionLinks U)

theorem originalKernel_eq {N : ℕ+} (U : Paper.GaugeField (N*2)) :
    originalKernel U = -(Paper.onSpin Paper.chargeConj * Paper.overlap
      (fun _ => ((N.val/2:ℕ) : ZMod N.val)) (Paper.fermionLinks U)) := by
  unfold originalKernel
  rw [originalCharge_eq, Paper.spin_neg, neg_mul]

/-- Original-charge integral on the actual Target's unchanged fine gauge law.
The Grassmann ordering is the literal target order; the fixed orientation
normalizer has not been replaced by a sectorwise division. -/
def originalIntegral {N : ℕ+} (β : ℝ) (c : Paper.SU2 → ℝ)
    (F : Paper.GaugeField (N*2) → Paper.Grassmann N) : ℂ :=
  ∫ U, Paper.wilsonWeight β c U * Paper.berezin (Paper.gaussian (originalKernel U) * F U)
    ∂Paper.gaugeMeasure (N*2)

/-- Actual integrated same-law equality, for all ordered exterior sources. -/
theorem latticeIntegral_phaseMap {N : ℕ+} (β : ℝ) (c : Paper.SU2 → ℝ)
    (F : Paper.GaugeField (N*2) → Paper.Grassmann N) :
    Paper.latticeIntegral β c F = originalIntegral β c (fun U => phaseMap N (F U)) := by
  unfold Paper.latticeIntegral originalIntegral
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  have h := berezin_phaseMap (Paper.gaussian
    (Paper.onSpin Paper.chargeConj * Paper.overlap (fun _ => ((N.val/2:ℕ):ZMod N.val))
      (Paper.fermionLinks U)) * F U)
  rw [map_mul, phaseMap_gaussian, ← originalKernel_eq] at h
  exact congrArg (fun z : ℂ => (Paper.wilsonWeight β c U : ℂ)*z) h.symm

/-- Exact common denominator equality; in particular zero-mode configurations
are not discarded, and no division by a pointwise Pfaffian is made. -/
theorem latticeVacuum_phaseMap {N : ℕ+} (β : ℝ) (c : Paper.SU2 → ℝ) :
    Paper.latticeIntegral (N:=N) β c (fun _ => 1) = originalIntegral (N:=N) β c (fun _ => 1) := by
  rw [latticeIntegral_phaseMap]
  congr 1
  funext U
  exact map_one _

/-- Genuine same normalizing integrated vacuum in both conventions. This identity
is algebraic; use it for physical expectation only with a proved nonzero vacuum. -/
theorem expectation_phaseMap {N : ℕ+} (β : ℝ) (c : Paper.SU2 → ℝ)
    (F : Paper.GaugeField (N*2) → Paper.Grassmann N) :
    Paper.expectation β c F = originalIntegral β c (fun U => phaseMap N (F U)) /
      originalIntegral (N:=N) β c (fun _ => 1) := by
  unfold Paper.expectation
  rw [latticeIntegral_phaseMap, latticeVacuum_phaseMap]

#print axioms originalCharge_eq
#print axioms phaseMap_gluino
#print axioms phase_dimension
#print axioms berezin_phaseMap
#print axioms phaseMap_pair
#print axioms phaseMap_gaussian
#print axioms phaseMap_centeredBilinear
#print axioms latticeIntegral_phaseMap
#print axioms latticeVacuum_phaseMap
#print axioms expectation_phaseMap
end
end Step17Source.Bilinear
