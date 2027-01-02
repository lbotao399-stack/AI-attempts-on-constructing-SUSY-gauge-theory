import GramIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Matrix.Order
import YM.CF.Operator.Basic

/-! # Exponential preservation of a closed cone by a shifted generator

The shift can diverge as the correction shrinks. At each fixed correction
its only contribution to the exponential is a positive real scalar.
-/
namespace Paper.Reflection
open Filter
open scoped Topology
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (K : Set E) (hc : IsClosed K) (hz : (0:E) ∈ K)
variable (ha : ∀ x ∈ K, ∀ y ∈ K, x+y ∈ K)
variable (hs : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ K, r • x ∈ K)
include hc hz ha hs

theorem cone_exp (L : E →L[ℝ] E) (hl : ∀ x ∈ K, L x ∈ K) (x : E) (hx : x ∈ K) :
    NormedSpace.exp L x ∈ K := by
  have hp (n : ℕ) : (L^n) x ∈ K := by
    induction n with
    | zero => rw [pow_zero]; exact hx
    | succ n ih => rw [pow_succ']; exact hl _ ih
  have ht := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) L).tendsto_sum_nat
  have he : Continuous (fun T : E →L[ℝ] E => T x) := by fun_prop
  refine hc.mem_of_tendsto ((he.tendsto _).comp ht) (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,sum_apply,smul_apply]
  exact Finset.sum_induction _ (fun a => a ∈ K) (fun x y hx hy => ha x hx y hy)
    hz (fun i _ => hs _ (by positivity) _ (hp i))

theorem cone_exp_shift (L : E →L[ℝ] E) (c : ℝ)
    (hl : ∀ x ∈ K, c • x + L x ∈ K) (x : E) (hx : x ∈ K) :
    NormedSpace.exp L x ∈ K := by
  haveI : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let S := algebraMap ℝ (E →L[ℝ] E) c
  have hc' : Commute S L := Algebra.commutes _ _
  have hS (y : E) : S y = c • y := by
    rw [show S = c • (1 : E →L[ℝ] E) from Algebra.algebraMap_eq_smul_one c]
    rfl
  have h := cone_exp K hc hz ha hs (S+L)
    (fun y hy => by rw [add_apply,hS]; exact hl y hy) x hx
  rw [NormedSpace.exp_add_of_commute hc'] at h
  have he : NormedSpace.exp S = Real.exp c • (1 : E →L[ℝ] E) := by
    rw [Real.exp_eq_exp_ℝ,← Algebra.algebraMap_eq_smul_one,NormedSpace.algebraMap_exp_comm]
  rw [he,smul_mul_assoc,one_mul,smul_apply] at h
  have h' := hs _ (inv_pos.mpr (Real.exp_pos c)).le _ h
  rwa [inv_smul_smul₀ (Real.exp_pos c).ne'] at h'

theorem cone_exp_limit (L R : E →L[ℝ] E)
    (hl : ∀ t : ℝ, 0 < t → ∀ x ∈ K, t⁻¹ • x + (L x + t • R x) ∈ K)
    (x : E) (hx : x ∈ K) : NormedSpace.exp L x ∈ K := by
  haveI : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have h : Continuous (fun t : ℝ => NormedSpace.exp (L + t • R) x) := by
    exact (NormedSpace.exp_continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have ht := h.continuousWithinAt (s:=Set.Ioi 0) (x:=0)
  rw [ContinuousWithinAt,zero_smul,add_zero] at ht
  refine hc.mem_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact cone_exp_shift K hc hz ha hs (L+t • R) t⁻¹
    (fun y hy => by simpa using hl t ht y hy) x hx

end
end Paper.Reflection

/-! # Positivity for the creation and removal channel generator

Combine the sample and half-state indices into a single matrix index.
A and all channels can then be block diagonal in the sample index. The
proof does not require the drift to be self-adjoint.
-/
namespace Paper.Reflection
open scoped MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
set_option synthInstance.maxSize 6000
set_option maxRecDepth 4000
noncomputable section
variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι]

def gramGenerator (A : Matrix n n ℂ) (D : ι → Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  ContinuousLinearMap.mul ℝ _ A + (ContinuousLinearMap.mul ℝ _).flip (star A) +
    ∑ i, ContinuousLinearMap.mulLeftRight ℝ _ (D i) (star (D i))

theorem gramGenerator_apply (A : Matrix n n ℂ) (D : ι → Matrix n n ℂ) (M : Matrix n n ℂ) :
    gramGenerator A D M = A * M + M * star A + ∑ i, D i * M * star (D i) := by
  simp [gramGenerator,sum_apply]

private theorem gram_square (A M : Matrix n n ℂ) {t : ℝ} (ht : 0 < t) :
    t⁻¹ • ((1 + t • A) * M * star (1 + t • A)) =
      t⁻¹ • M + (A * M + M * star A + t • (A * M * star A)) := by
  rw [star_add,star_one,star_smul,star_trivial,add_mul,one_mul,smul_mul_assoc,
    mul_add,mul_one,mul_smul_comm,add_mul,smul_mul_assoc,smul_add,smul_add,
    inv_smul_smul₀ ht.ne',inv_smul_smul₀ ht.ne']
  abel

theorem gram_exp_nonneg (A : Matrix n n ℂ) (D : ι → Matrix n n ℂ) (M : Matrix n n ℂ)
    (hM : 0 ≤ M) : 0 ≤ NormedSpace.exp (gramGenerator A D) M := by
  refine cone_exp_limit (Set.Ici (0 : Matrix n n ℂ)) isClosed_Ici (show (0 : Matrix n n ℂ) ≤ 0 from le_rfl)
    (fun x hx y hy => show (0 : Matrix n n ℂ) ≤ x+y from add_nonneg (show 0 ≤ x from hx) (show 0 ≤ y from hy))
    (fun r hr x hx => show (0 : Matrix n n ℂ) ≤ r • x from smul_nonneg hr (show 0 ≤ x from hx))
    (gramGenerator A D) (ContinuousLinearMap.mulLeftRight ℝ _ A (star A)) ?_ M hM
  intro t ht X hx
  change 0 ≤ X at hx
  change 0 ≤ t⁻¹ • X + (gramGenerator A D X + t • (A * X * star A))
  rw [gramGenerator_apply,add_right_comm (A * X + X * star A),← add_assoc,
    ← gram_square A X ht]
  exact add_nonneg (smul_nonneg (inv_nonneg.mpr ht.le)
    (star_right_conjugate_nonneg hx _))
    (Finset.sum_nonneg fun i _ => star_right_conjugate_nonneg hx _)

end
end Paper.Reflection

/-! # Pairing the half configurations as blocks of one positive evolution -/
namespace Paper.Reflection
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
set_option synthInstance.maxSize 8000
set_option maxRecDepth 4000
noncomputable section
variable {n ι σ : Type} [Fintype n] [DecidableEq n] [Fintype ι]
variable [Fintype σ] [DecidableEq σ]

def pairGenerator (A B : Matrix n n ℂ) (D E : ι → Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  ContinuousLinearMap.mul ℝ _ A + (ContinuousLinearMap.mul ℝ _).flip (star B) +
    ∑ i, ContinuousLinearMap.mulLeftRight ℝ _ (D i) (star (E i))

theorem pairGenerator_apply (A B : Matrix n n ℂ) (D E : ι → Matrix n n ℂ)
    (M : Matrix n n ℂ) :
    pairGenerator A B D E M = A * M + M * star B + ∑ i, D i * M * star (E i) := by
  simp [pairGenerator,_root_.sum_apply]

def sampleBlock (x y : σ) : Matrix (n × σ) (n × σ) ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M.submatrix (fun a => (a,x)) (fun b => (b,y))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

omit [DecidableEq n] [DecidableEq σ] in
theorem sampleBlock_apply (x y : σ) (M : Matrix (n × σ) (n × σ) ℂ) (a b : n) :
    sampleBlock x y M a b = M (a,x) (b,y) := rfl

omit [DecidableEq n] in
theorem sampleBlock_left (A : σ → Matrix n n ℂ) (x y : σ)
    (M : Matrix (n × σ) (n × σ) ℂ) :
    sampleBlock x y (blockDiagonal A * M) = A x * sampleBlock x y M := by
  ext i j
  simp [sampleBlock_apply,Matrix.mul_apply,Fintype.sum_prod_type,blockDiagonal_apply]

omit [DecidableEq n] in
theorem sampleBlock_right (A : σ → Matrix n n ℂ) (x y : σ)
    (M : Matrix (n × σ) (n × σ) ℂ) :
    sampleBlock x y (M * star (blockDiagonal A)) = sampleBlock x y M * star (A y) := by
  rw [Matrix.star_eq_conjTranspose,blockDiagonal_conjTranspose]
  ext i j
  simp [sampleBlock_apply,Matrix.mul_apply,Fintype.sum_prod_type,blockDiagonal_apply,
    Matrix.star_eq_conjTranspose]

variable (A : σ → Matrix n n ℂ) (D : σ → ι → Matrix n n ℂ)
variable (M : Matrix (n × σ) (n × σ) ℂ)

theorem sampleBlock_generator (x y : σ) :
    sampleBlock x y (gramGenerator (blockDiagonal A)
      (fun i => blockDiagonal (fun z => D z i)) M) =
    pairGenerator (A x) (A y) (D x) (D y) (sampleBlock x y M) := by
  simp only [gramGenerator_apply,pairGenerator_apply,map_add,map_sum,
    sampleBlock_right,sampleBlock_left]

private theorem clm_exp_intertwine {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] E) (R : F →L[ℝ] F) (P : E →L[ℝ] F)
    (h : ∀ v, P (L v) = R (P v)) (v : E) :
    P (NormedSpace.exp L v) = NormedSpace.exp R (P v) := by
  have hp (j : ℕ) : P ((L^j) v) = (R^j) (P v) := by
    induction j with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ j ih =>
      rw [pow_succ',pow_succ']
      exact (h ((L^j) v)).trans (congrArg R ih)
  have hl : Continuous (fun T : E →L[ℝ] E => P (T v)) := by fun_prop
  have hr : Continuous (fun T : F →L[ℝ] F => T (P v)) := by fun_prop
  have tl := (hl.tendsto _).comp (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) L).tendsto_sum_nat
  have tr := (hr.tendsto _).comp (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) R).tendsto_sum_nat
  refine tendsto_nhds_unique (tl.congr' (Filter.Eventually.of_forall fun i => ?_)) tr
  simp only [Function.comp_apply,_root_.sum_apply,_root_.smul_apply,map_sum,map_smul,hp]

theorem sampleBlock_exp (x y : σ) :
    sampleBlock x y (NormedSpace.exp (gramGenerator (blockDiagonal A)
      (fun i => blockDiagonal (fun z => D z i))) M) =
    NormedSpace.exp (pairGenerator (A x) (A y) (D x) (D y)) (sampleBlock x y M) :=
  clm_exp_intertwine _ _ _ (fun V => sampleBlock_generator A D V x y) M

end
end Paper.Reflection

/-! # Integrated paired evolution with a whole insertion between two layers

The finite sample proof includes independent boundary vectors, maps and
drift matrices at each half configuration. Integration requires only
the diagonal and two-sample scalar kernels to be integrable.
-/
namespace Paper.Reflection
open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
set_option synthInstance.maxSize 8000
set_option maxRecDepth 5000
noncomputable section
variable {n ι σ X : Type} [Fintype n] [DecidableEq n] [Fintype ι]
variable [Fintype σ] [DecidableEq σ]

omit [DecidableEq n] [DecidableEq σ] in
private theorem sum_of_nonneg_blocks (M : Matrix (n × σ) (n × σ) ℂ)
    (h : 0 ≤ M) (v : σ → n → ℂ) :
    0 ≤ ∑ i, ∑ j, (star (v i) ⬝ᵥ (sampleBlock i j M *ᵥ v j)).re := by
  let w : n × σ → ℂ := fun p => v p.2 p.1
  have hp := (Complex.nonneg_iff.mp
    ((Matrix.nonneg_iff_posSemidef.mp h).dotProduct_mulVec_nonneg w)).1
  have he : star w ⬝ᵥ (M *ᵥ w) =
      ∑ i, ∑ j, star (v i) ⬝ᵥ (sampleBlock i j M *ᵥ v j) := by
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Fintype.sum_prod_type,
      Finset.mul_sum,sampleBlock_apply,w]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  simpa only [he,Complex.re_sum] using hp

variable (A : X → Matrix n n ℂ) (D : X → ι → Matrix n n ℂ)
variable (B F : X → Matrix n n ℂ) (v : X → n → ℂ)

def pairedReading (x y : X) : ℝ :=
  let L := pairGenerator (A x) (A y) (D x) (D y)
  (star (v x) ⬝ᵥ (NormedSpace.exp L
    (F x * NormedSpace.exp L (B x * star (B y)) * star (F y)) *ᵥ v y)).re

theorem paired_sample (x : σ → X) :
    0 ≤ ∑ i, ∑ j, pairedReading A D B F v (x i) (x j) := by
  let H : Matrix (n × σ) n ℂ := Matrix.of (fun p a => B (x p.2) p.1 a)
  let V := blockDiagonal (F ∘ x)
  let G := gramGenerator (blockDiagonal (A ∘ x)) (fun i => blockDiagonal (fun p => D (x p) i))
  have hb : 0 ≤ H * Hᴴ := (posSemidef_self_mul_conjTranspose H).nonneg
  have hg (M : Matrix (n × σ) (n × σ) ℂ) (hM : 0 ≤ M) : 0 ≤ NormedSpace.exp G M :=
    gram_exp_nonneg _ _ _ hM
  have hs (i j : σ) : sampleBlock i j (H * Hᴴ) = B (x i) * star (B (x j)) := by
    ext a b
    simp only [sampleBlock_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.star_apply,H,Matrix.of_apply]
  have p := sum_of_nonneg_blocks _
    (hg _ (star_right_conjugate_nonneg (hg _ hb) V)) (v ∘ x)
  have e (M : Matrix (n × σ) (n × σ) ℂ) (i j : σ) :
      sampleBlock i j (NormedSpace.exp G M) =
        NormedSpace.exp (pairGenerator (A (x i)) (A (x j)) (D (x i)) (D (x j))) (sampleBlock i j M) :=
    sampleBlock_exp (A ∘ x) (D ∘ x) M i j
  simpa only [e,V,sampleBlock_right,sampleBlock_left,hs,Function.comp_apply,pairedReading] using p

theorem paired_integral [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hi : Integrable (Function.uncurry (pairedReading A D B F v)) (μ.prod μ))
    (hd : Integrable (fun x => pairedReading A D B F v x x) μ) :
    0 ≤ ∫ x, ∫ y, pairedReading A D B F v x y ∂μ ∂μ :=
  gram_integral_nonneg _ hi hd (fun _ => paired_sample A D B F v)

end
end Paper.Reflection
