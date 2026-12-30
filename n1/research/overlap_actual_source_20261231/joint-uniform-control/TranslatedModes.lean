import FullCorrectionReceiver

/-! Limits §5: a genuine uniform product bound over independently translated
fixed physical boxes (not a common translation) supplies a uniform bound on
actual local Fourier mode coefficients. The source bound itself is explicitly
an input, not inferred from arbitrary compact-dependent constants. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap BigOperators ContDiff
open Filter Set Step18.Canonical Step16Joint Step17Prep.Product Step17Prep.Exponent
open Step17Prep.Jet Step17Prep.JointDensity Step17Prep.JointDensity.Port Step17Prep.JointRealization
namespace Step17Prep.JointUniform

abbrev fixedScale : ℝ := 1/16
theorem fixedScale_ne : fixedScale≠0 := by norm_num

/-- The actual uniform local product condition over independently chosen
one-position physical translates. The fixed full physical box has side 16
(corresponding to the outer flat [-1/2,1/2] cell at fixed scale 1/16).
No dependence of the constant on the independent centres is permitted. -/
structure UniformTranslatedProductBound (F : Coeff Letter) where
  order : (k : ℕ) → (Fin k→Paper.Field) → ℕ
  constant : (k : ℕ) → (Fin k→Paper.Field) → ℝ
  nonneg : ∀k a,0≤constant k a
  bound : ∀ (k : ℕ) (a : Fin k→Paper.Field) (v : Configuration k) (f : Fin k→JointTest 1),
      (∀j x,x∈tsupport (f j) → ∀ μ, |x 0 μ-v j μ|≤8) →
      ‖F (labelList a f)‖≤constant k a * ∏ j,jet (order k a) (f j)

/-- Physically lifted flat factor translated by its own position's centre. -/
def movedFlat (v : Paper.Space) : FlatTest 4 →L[ℂ] JointTest 1 :=
  (SchwartzMap.compSubConstCLM ℂ (fun _ : Fin 1=>v)).comp (liftFlat fixedScale fixedScale_ne)

@[simp] theorem movedFlat_apply (v : Paper.Space) (f : FlatTest 4) (x : Configuration 1) :
    movedFlat v f x=f (scaledPoint fixedScale fixedScale_ne (x 0-v)) := rfl

/-- The moved mode (and every supported flat test) reads in its literal
independently shifted side-16 physical box. -/
theorem movedFlat_support (v : Paper.Space) (f : FlatTest 4)
    (hf : tsupport f⊆closedCube 4 (origin 4)) :
    ∀ x∈tsupport (movedFlat v f),∀ μ, |x 0 μ-v μ|≤8 := by
  intro x hx μ
  have hp : x-(fun _ : Fin 1=>v) ∈ tsupport (liftFlat fixedScale fixedScale_ne f) :=
    tsupport_comp_subset_preimage (liftFlat fixedScale fixedScale_ne f)
      (f:=fun y : Configuration 1 => y-(fun _=>v)) (continuous_id.sub continuous_const) hx
  have hq := liftFlat_support fixedScale fixedScale_ne f hf hp
  have h := hq μ (mem_univ μ)
  change fixedScale*(x 0 μ-v μ) ∈ Icc (origin 4 μ) (origin 4 μ+1) at h
  norm_num [origin] at h
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

/-- Translating each physical profile changes no unweighted derivative jet;
the only cost is the same fixed finite-order scale independent of v. -/
theorem movedFlat_jet (v : Paper.Space) (m : ℕ) (f : FlatTest 4) :
    jet m (movedFlat v f) ≤ (max 1 ‖(pointWordCLE fixedScale fixedScale_ne).toContinuousLinearMap‖)^m * jetMax 4 m f := by
  change jet m (translateTest v (liftFlat fixedScale fixedScale_ne f)) ≤ _
  rw [jet_translate]
  exact liftFlat_jet fixedScale fixedScale_ne m f

/-- Actual flat multilinear source W_v with the same physical labels and an
independent displacement at every position. -/
def movedMulti (F : Coeff Letter) (hF : ProfileLinear F) {k : ℕ}
    (a : Fin k→Paper.Field) (v : Configuration k) : MultilinearMap ℂ (fun _ : Fin k=>FlatTest 4) ℂ :=
  (physicalMulti F hF a).compLinearMap (fun j=>(movedFlat (v j)).toLinearMap)

@[simp] theorem movedMulti_apply (F : Coeff Letter) (hF : ProfileLinear F) {k : ℕ}
    (a : Fin k→Paper.Field) (v : Configuration k) (f : Fin k→FlatTest 4) :
    movedMulti F hF a v f=F (labelList a (fun j=>movedFlat (v j) (f j))) := rfl

/-- One common bound on all W_v in the fixed flat unit cell, from the
physical uniform bound on independently translated fixed boxes. -/
theorem movedMulti_boxBound (F : Coeff Letter) (hF : ProfileLinear F) (h : UniformTranslatedProductBound F)
    {k : ℕ} (a : Fin k→Paper.Field) :
    ∃ C : ℝ,0≤C ∧ ∀v : Configuration k,BoxProductBound (movedMulti F hF a v) (h.order k a) C := by
  let m := h.order k a
  let D := (max 1 ‖(pointWordCLE fixedScale fixedScale_ne).toContinuousLinearMap‖)^m
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨h.constant k a*D^k,mul_nonneg (h.nonneg k a) (pow_nonneg hD _),?_⟩
  intro v f hf
  rw [movedMulti_apply]
  calc
    _ ≤ h.constant k a * ∏j,jet m (movedFlat (v j) (f j)) := h.bound k a v _
      (fun j=>movedFlat_support (v j) (f j) (hf j))
    _ ≤ h.constant k a * ∏j,D*jetMax 4 m (f j) := by
      apply mul_le_mul_of_nonneg_left _ (h.nonneg k a)
      apply Finset.prod_le_prod (fun _ _=>apply_nonneg _ _)
      intro j hj
      exact movedFlat_jet (v j) m (f j)
    _ = _ := by simp [Finset.prod_mul_distrib,mul_assoc,m]

/-- The bound for the fixed-box kernel may be chosen uniformly over ALL
multilinear maps with the same order and constant of their local product
estimate. This is the quantitative dependence hidden by the earlier
existential local theorem, not a new physical assertion. -/
theorem uniformKernel_bound (k m : ℕ) (hk : 0<k) (C : ℝ) (hC : 0≤C) :
    ∃ B : ℝ,0≤B ∧ ∀ (W : MultilinearMap ℂ (fun _ : Fin k=>FlatTest 4) ℂ)
      (hW : BoxProductBound W m C) (f : BoxTest (4*k)),
        ‖boxKernel hk W m C hC hW f‖≤B*jetMax (4*k) (k*m+4*k+2) f := by
  obtain ⟨D,hD,hmode⟩ := mode_jet_growth m
  let A := C*D^k
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨A*(2*2^(4*k)),by positivity,?_⟩
  intro W hW f
  have hWgrowth (n : Fin (4*k)→ℤ) : ‖W (blockMode n)‖≤A*((radius n:ℝ)+1)^(k*m) := by
    calc
      _ ≤ C*∏j,jetMax 4 m (blockMode n j) := hW _ (fun j=>mode_support _ _ _ _)
      _ ≤ C*∏_j : Fin k,D*((radius n:ℝ)+1)^m := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply Finset.prod_le_prod (fun _ _=>apply_nonneg _ _)
        intro j hj
        apply (hmode (positionBlock n j)).trans
        apply mul_le_mul_of_nonneg_left _ hD
        apply pow_le_pow_left₀ (by positivity)
        have hle : (radius (positionBlock n j):ℝ)≤radius n := by exact_mod_cast positionBlock_radius_le n j
        linarith
      _ = _ := by simp [A,mul_pow,←pow_mul,mul_assoc,Nat.mul_comm]
  let r := k*m+4*k+2
  have hJ : 0≤jetMax (4*k) r f := apply_nonneg _ _
  have hterm (n : Fin (4*k)→ℤ) : ‖kernelTerm W f n‖≤A*jetMax (4*k) r f*weight (4*k) n := by
    have hp : 0<(radius n:ℝ)+1 := by positivity
    unfold kernelTerm
    rw [norm_mul]
    calc
      _ ≤ (jetMax (4*k) r f/((radius n:ℝ)+1)^r)*(A*((radius n:ℝ)+1)^(k*m)) :=
        mul_le_mul (box_coeff_bound (by omega) _ f n) (hWgrowth n) (norm_nonneg _) (by positivity)
      _ = _ := by unfold r weight; rw [show k*m+4*k+2=k*m+(4*k+2) by omega,pow_add]; field_simp
  change ‖∑' n,kernelTerm W f n‖≤_
  calc
    _ ≤ ∑' n,‖kernelTerm W f n‖ := norm_tsum_le_tsum_norm ((kernelTerm_summable hk W m C hC hW f).norm)
    _ ≤ ∑' n,A*jetMax (4*k) r f*weight (4*k) n :=
      ((kernelTerm_summable hk W m C hC hW f).norm).tsum_le_tsum hterm ((summable_weight (4*k)).mul_left _)
    _ ≤ _ := by
      rw [tsum_mul_left]
      calc
        _ ≤ (A*jetMax (4*k) r f)*(2*2^(4*k)) := mul_le_mul_of_nonneg_left (tsum_weight_le (4*k)) (mul_nonneg hA hJ)
        _ = _ := by ring

#print axioms movedFlat_support
#print axioms movedFlat_jet
#print axioms movedMulti_boxBound
#print axioms uniformKernel_bound
end Step17Prep.JointUniform
