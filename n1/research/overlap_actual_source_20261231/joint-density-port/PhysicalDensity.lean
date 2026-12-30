import FlatFourierDensity

/-! Unconditional exact `ProductDensity` of the physical canonical joint
Schwartz tests. Use the prior Step16 Fourier reconstruction and its verified
4D block factorization, not the unported 4.19 donor or a new Fourier theorem. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap ContDiff BigOperators
open Filter Set Step18.Canonical Step16Joint Step17Prep.JointDensity
namespace Step17Prep.JointDensity.Port

/-- Explicit scaled flattening of the physical 4k coordinates, in the same
component order as the prior Step16 cutoffMode_position_factor. -/
def scaledFlatLinear (k : ℕ) (s : ℝ) (hs : s≠0) : Configuration k ≃ₗ[ℝ] (Fin (4*k)→ℝ) where
  toFun x q := s*x (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1
  invFun y j := WithLp.toLp 2 (fun μ=>s⁻¹*y (finProdFinEquiv (μ,j)))
  left_inv x := by
    ext j μ
    change s⁻¹*(s*x (finProdFinEquiv.symm (finProdFinEquiv (μ,j))).2
      (finProdFinEquiv.symm (finProdFinEquiv (μ,j))).1)=x j μ
    rw [Equiv.symm_apply_apply,←mul_assoc,inv_mul_cancel₀ hs,one_mul]
  right_inv y := by
    funext q
    change s*(s⁻¹*y (finProdFinEquiv (finProdFinEquiv.symm q)))=y q
    rw [Equiv.apply_symm_apply,←mul_assoc,mul_inv_cancel₀ hs,one_mul]
  map_add' x y := by
    funext q
    change s*(x (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1+y (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1)=_
    exact mul_add _ _ _
  map_smul' c x := by
    funext q
    change s*(c*x (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1)=c*(s*x (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1)
    ring

def scaledFlat (k : ℕ) (s : ℝ) (hs : s≠0) : Configuration k ≃L[ℝ] (Fin (4*k)→ℝ) :=
  (scaledFlatLinear k s hs).toContinuousLinearEquiv

@[simp] theorem scaledFlat_apply (k : ℕ) (s : ℝ) (hs : s≠0) (x : Configuration k) (q : Fin (4*k)) :
    scaledFlat k s hs x q=s*x (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1 := rfl

/-- Actual four physical coordinates scaled by precisely the same constant. -/
def scaledPointLinear (s : ℝ) (hs : s≠0) : Paper.Space ≃ₗ[ℝ] (Fin 4→ℝ) where
  toFun x μ := s*x μ
  invFun y := WithLp.toLp 2 (fun μ=>s⁻¹*y μ)
  left_inv x := by ext μ; change s⁻¹*(s*x μ)=x μ; rw [←mul_assoc,inv_mul_cancel₀ hs,one_mul]
  right_inv y := by funext μ; change s*(s⁻¹*y μ)=y μ; rw [←mul_assoc,mul_inv_cancel₀ hs,one_mul]
  map_add' x y := by funext μ; exact mul_add _ _ _
  map_smul' c x := by funext μ; change s*(c*x μ)=c*(s*x μ); ring

def scaledPoint (s : ℝ) (hs : s≠0) : Paper.Space ≃L[ℝ] (Fin 4→ℝ) :=
  (scaledPointLinear s hs).toContinuousLinearEquiv

@[simp] theorem scaledPoint_apply (s : ℝ) (hs : s≠0) (x : Paper.Space) (μ : Fin 4) :
    scaledPoint s hs x μ=s*x μ := rfl

/-- Flattening does not mix distinct word positions. -/
theorem scaledFlat_block {k : ℕ} (s : ℝ) (hs : s≠0) (x : Configuration k) (j : Fin k) :
    positionBlock (scaledFlat k s hs x) j = scaledPoint s hs (x j) := by
  funext μ
  simp [positionBlock]

/-- Every flat Fourier mode transported back to the actual joint coordinates
is a product of compact one-point tests on Paper.Space. -/
theorem mode_product {k : ℕ} (s : ℝ) (hs : s≠0) (a : Fin (4*k)→ℝ)
    (δ : ℝ) (hδ : 0<δ) (n : Fin (4*k)→ℤ) :
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaledFlat k s hs) (modeTest a δ hδ n) ∈ ProductSet k := by
  let φ (j : Fin k) : OneTest := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaledPoint s hs)
    (modeTest (positionBlock a j) δ hδ (positionBlock n j))
  refine ⟨φ,?_,?_⟩
  · intro j
    exact (mode_compact (positionBlock a j) δ hδ (positionBlock n j)).comp_homeomorph (scaledPoint s hs).toHomeomorph
  · intro x
    change cutoffMode (4*k) a δ n (scaledFlat k s hs x)=∏ j, cutoffMode 4 (positionBlock a j) δ (positionBlock n j) (scaledPoint s hs (x j))
    rw [cutoffMode_position_factor]
    exact Finset.prod_congr rfl (fun j _=>by rw [scaledFlat_block])

/-- Move a compact arbitrary joint profile into the middle half of the unit
cell by one common nonzero scale and the exact coordinate equivalence. -/
theorem scaled_support {k : ℕ} (f : JointTest k) (hf : HasCompactSupport f) :
    ∃ s : ℝ, ∃ hs : 0<s,
      ∀ y∈tsupport (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaledFlat k s hs.ne').symm f),
        ∀ q : Fin (4*k), |y q|≤(1:ℝ)/4 := by
  obtain ⟨B,hB⟩ := hf.isCompact.isBounded.exists_norm_le
  let s : ℝ := (4*(|B|+1))⁻¹
  have hs : 0<s := by dsimp [s]; positivity
  refine ⟨s,hs,?_⟩
  intro y hy q
  let e := scaledFlat k s hs.ne'
  let x := e.symm y
  have hx : x∈tsupport f := tsupport_comp_subset_preimage f e.symm.continuous hy
  have hcoord : |x (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1|≤|B| := by
    rw [←Real.norm_eq_abs]
    exact ((PiLp.norm_apply_le _ _).trans (norm_le_pi_norm x _)).trans ((hB x hx).trans (le_abs_self _))
  have hyq : y q = s*x (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1 := by
    rw [← e.apply_symm_apply y]
    rfl
  rw [hyq,abs_mul,abs_of_nonneg hs.le]
  apply (mul_le_mul_of_nonneg_left hcoord hs.le).trans
  dsimp [s]
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ (by positivity : 0 < 4*(|B|+1))).mpr
  ring_nf
  linarith

/-- Dimension-positive variant of the proven flat Fourier convergence. -/
theorem partialModes_tendsto_pos {d : ℕ} (hd : 0<d) (a : Fin d→ℝ) (δ : ℝ) (hδ : 0<δ)
    (f : FlatTest d) (hc : HasCompactSupport f) (hs : tsupport f ⊆ openCube d a)
    (hh : ∀x∈Function.support f,∀i,a i+δ≤x i ∧ x i≤a i+1-δ) :
    Tendsto (partialModes a δ hδ f) atTop (𝓝 f) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  exact partialModes_tendsto a δ hδ f hc hs hh

/-- A positive-arity compact joint Schwartz test is in the closed span of
actual compact one-point products. The finite Fourier partial sums pulled
back by the exact coordinate equivalence prove this directly. -/
theorem compact_product_closure {k : ℕ} (hk : 0<k) (f : JointTest k) (hf : HasCompactSupport f) :
    f∈closure (Submodule.span ℂ (ProductSet k) : Set (JointTest k)) := by
  classical
  obtain ⟨s,hs,hbound⟩ := scaled_support f hf
  let e := scaledFlat k s hs.ne'
  let g : FlatTest (4*k) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm f
  let a : Fin (4*k)→ℝ := fun _=> -1/2
  let δ : ℝ := 1/4
  have hδ : 0<δ := by norm_num [δ]
  have hgc : HasCompactSupport g := hf.comp_homeomorph e.symm.toHomeomorph
  have hgS : tsupport g ⊆ openCube (4*k) a := by
    intro y hy q hq
    have hb := abs_le.mp (hbound y hy q)
    dsimp [a]
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have hgsmall : ∀ y∈Function.support g,∀q,a q+δ≤y q ∧ y q≤a q+1-δ := by
    intro y hy q
    have hb := abs_le.mp (hbound y (subset_tsupport g hy) q)
    dsimp [a,δ]
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
  let T : FlatTest (4*k)→L[ℂ] JointTest k := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
  have hfix : T g = f := by ext x; change f (e.symm (e x)) = f x; rw [e.symm_apply_apply]
  have ht := T.continuous.continuousAt.tendsto.comp (partialModes_tendsto_pos (by omega : 0<4*k) a δ hδ g hgc hgS hgsmall)
  rw [hfix] at ht
  apply isClosed_closure.mem_of_tendsto ht
  filter_upwards with t
  apply subset_closure
  change T (partialModes a δ hδ g t) ∈ Submodule.span ℂ (ProductSet k)
  unfold partialModes
  rw [map_sum]
  apply Submodule.sum_mem
  intro n hn
  rw [map_smul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact mode_product s hs.ne' a δ hδ n

/-- Actual zero-point space: it consists of one point, so every test is a
scalar multiple of the genuine empty product/vacuum test. -/
theorem zero_product_closure (f : JointTest 0) :
    f∈closure (Submodule.span ℂ (ProductSet 0) : Set (JointTest 0)) := by
  apply subset_closure
  have h : emptyTest ∈ ProductSet 0 := by
    refine ⟨Fin.elim0,(fun j=>Fin.elim0 j),?_⟩
    intro x; simp
  have hf : f = f 0 • emptyTest := by
    ext x
    rw [show x=0 from Subsingleton.elim _ _]
    simp
  rw [hf]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h)

/-- UNCONDITIONAL density of actual compact products in the physical
canonical joint Schwartz space, the exact proposition used in the locked
joint-density packet. No donor density assumption remains. -/
theorem productDensity : ProductDensity := by
  intro k f
  by_cases hk : k=0
  · subst k; exact zero_product_closure f
  · apply isClosed_closure.mem_of_tendsto (compactCutoff_tendsto f)
    filter_upwards with N
    exact compact_product_closure (Nat.pos_of_ne_zero hk) (compactCutoff N f) (compactCutoff_hasCompactSupport N f)

#print axioms scaledFlat
#print axioms mode_product
#print axioms scaled_support
#print axioms compact_product_closure
#print axioms zero_product_closure
#print axioms productDensity
end Step17Prep.JointDensity.Port
