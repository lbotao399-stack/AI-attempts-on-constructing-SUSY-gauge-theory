import NativeBound.Supply

/-! The original Columns(2) reference in the actual radial-tensor
type coordinates of the true Field n. No Raw factor-count decomposition
is permitted. Every projector is on the genuine finite radial type
summand, supplied by the original classical probe identification. -/
noncomputable section
open scoped BigOperators NativeBound Classical
open LatticeGap LatticeCharacter LevelFlow NativeFlow NativeBound
namespace ActualOldVisiblePhysical432

variable (τ : ℕ → Type) [∀ n, Fintype (τ n)]
variable (P : ∀ n, τ n → Module.End ℂ (Field n))
variable (m k : ∀ n, τ n → ℕ)

def actualRadialTypeProjectors432 : Prop :=
  (∀ n (x : Field n), (∑ t : τ n, P n t x)=x) ∧
  (∀ n (i j : τ n) (x : Field n),
    P n i (P n j x)=if i=j then P n i x else 0)

def actualReferenceTypeScale432 (α β : ℝ) (n : ℕ) (t : τ n) : ℂ :=
  ((α ^ m n t * β ^ k n t : ℝ) : ℂ)

def actualOriginalReferenceH432 (α β : ℝ) (n : ℕ) : Module.End ℂ (Field n) :=
  ∑ t : τ n, actualReferenceTypeScale432 τ m k α β n t • P n t

def actualOriginalReferenceInv432 (α β : ℝ) (n : ℕ) : Module.End ℂ (Field n) :=
  ∑ t : τ n, (actualReferenceTypeScale432 τ m k α β n t)⁻¹ • P n t

theorem actualOriginalReference_leftInverse432
    (hp : actualRadialTypeProjectors432 τ P)
    (α β : ℝ) (ha : 0<α) (hb : 0<β) (n : ℕ) (x : Field n) :
    actualOriginalReferenceInv432 τ P m k α β n
      (actualOriginalReferenceH432 τ P m k α β n x)=x := by
  classical
  unfold actualOriginalReferenceInv432 actualOriginalReferenceH432
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Finset.smul_sum]
  calc
    _ = ∑ t : τ n, P n t x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · rw [hp.2 n i i x,if_pos rfl,smul_smul,inv_mul_cancel₀]
        · simp
        · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (mul_pos (pow_pos ha _) (pow_pos hb _)))
      · intro j _ hij
        rw [hp.2 n i j x,if_neg hij.symm,smul_zero,smul_zero]
      · simp
    _ = x := hp.1 n x

def actualReferenceProjectorPrice432 (n : ℕ) : ℝ :=
  ∑ t : τ n, ∑ b : NativeBound.Slot n, ‖P n t (NativeBound.basis n b)‖

def actualReferenceUniformPrice432 (d : ℕ) : ℝ :=
  1+2^d * ∑ n ∈ Finset.Icc 1 d, actualReferenceProjectorPrice432 τ P n

theorem actualReferenceScaleInvBound432 (α β : ℝ)
    (ha : 1≤α) (hb : (1/2:ℝ)≤β) (n : ℕ) (t : τ n)
    (d : ℕ) (hk : k n t≤d) :
    ‖(actualReferenceTypeScale432 τ m k α β n t)⁻¹‖≤(2:ℝ)^d := by
  have hap : 0<α := lt_of_lt_of_le zero_lt_one ha
  have hbp : 0<β := lt_of_lt_of_le (by norm_num) hb
  unfold actualReferenceTypeScale432
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (pow_pos hap _) (pow_pos hbp _)),
    mul_inv_rev,←inv_pow,←inv_pow]
  have h1 : α⁻¹≤1 := (inv_le_one₀ hap).mpr ha
  have h2 : β⁻¹≤2 := by
    rw [inv_eq_one_div,div_le_iff₀ hbp]; linarith
  calc
    _ ≤ (2:ℝ)^k n t * 1^m n t :=
      mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hbp.le) h2 _)
        (pow_le_pow_left₀ (inv_nonneg.mpr hap.le) h1 _)
        (by positivity) (by positivity)
    _ ≤ 2^d := by
      simp only [one_pow,mul_one]
      exact pow_le_pow_right₀ (by norm_num) hk

theorem actualOriginalReference_fromRadialTypes432
    (d : ℕ) (hp : actualRadialTypeProjectors432 τ P)
    (hk : ∀ n, 0<n → n≤d → ∀ t : τ n, k n t≤n)
    (α β : ℝ) (ha : 1≤α) (hb : (1/2:ℝ)≤β) :
    Reference (actualOriginalReferenceH432 τ P m k α β)
      (actualReferenceUniformPrice432 τ P d) d := by
  classical
  intro n hn hnd x
  let y := actualOriginalReferenceH432 τ P m k α β n x
  have hleft := actualOriginalReference_leftInverse432 τ P m k hp α β
    (zero_lt_one.trans_le ha) ((show (0:ℝ)<1/2 by norm_num).trans_le hb) n x
  rw [←hleft]
  change ‖actualOriginalReferenceInv432 τ P m k α β n y‖≤_
  rw [actualOriginalReferenceInv432,LinearMap.sum_apply]
  calc
    _ ≤ ∑ t : τ n, ‖(actualReferenceTypeScale432 τ m k α β n t)⁻¹ • P n t y‖ :=
      norm_sum_le _ _
    _ ≤ ∑ t : τ n, 2^d * ((∑ b : NativeBound.Slot n, ‖P n t (NativeBound.basis n b)‖)*‖y‖) := by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_smul]
      exact mul_le_mul
        (actualReferenceScaleInvBound432 τ m k α β ha hb n t d ((hk n hn hnd t).trans hnd))
        (basis_cost (P n t) y) (norm_nonneg _) (by positivity)
    _ = 2^d * actualReferenceProjectorPrice432 τ P n * ‖y‖ := by
      unfold actualReferenceProjectorPrice432
      simp only [Finset.mul_sum,Finset.sum_mul]; ring
    _ ≤ actualReferenceUniformPrice432 τ P d * ‖y‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hprice : actualReferenceProjectorPrice432 τ P n ≤
          ∑ j ∈ Finset.Icc 1 d, actualReferenceProjectorPrice432 τ P j :=
        Finset.single_le_sum (fun j _=>by unfold actualReferenceProjectorPrice432; positivity)
          (Finset.mem_Icc.mpr ⟨hn,hnd⟩)
      unfold actualReferenceUniformPrice432
      have h := mul_le_mul_of_nonneg_left hprice (by positivity : 0≤(2:ℝ)^d)
      linarith

end ActualOldVisiblePhysical432
