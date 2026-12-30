import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/- Literal projected metric adjoint transfer of Original U08:
   G = L^-1 Eᴴ W_f E ; Tᴴ = L^-1 C_f E G^-1/2.
   C_f and inverse square root are the actual same band stationary
   positive metric factors (their analytic construction is separate). -/
namespace OriginalActualProjectedGram
open scoped Matrix BigOperators

variable {F C : Type*} [Fintype F] [Fintype C]

def fineGram (k : ℂ) (E : Matrix F C ℂ) (W : Matrix F F ℂ) : Matrix C C ℂ :=
  k • (Eᴴ * W * E)

def measuredAdj (k : ℂ) (E : Matrix F C ℂ) (A : Matrix F F ℂ) (B : Matrix C C ℂ) :
    Matrix F C ℂ := k • (A * E * B)

theorem actual_projected_gram (k : ℝ) (E : Matrix F C ℂ) (A W : Matrix F F ℂ)
    (B P : Matrix C C ℂ) (ha : Aᴴ = A) (hw : A*A = W)
    (hb : Bᴴ = B) (hg : B * fineGram (k : ℂ) E W * B = P) :
    (measuredAdj (k : ℂ) E A B)ᴴ * measuredAdj (k : ℂ) E A B = (k : ℂ) • P := by
  unfold measuredAdj fineGram at *
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ha, hb]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.smul_mul, Matrix.mul_smul]
  have hprod : B * (Eᴴ * A) * (A * E * B) = B * (Eᴴ * W * E) * B := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A A (E*B), hw]
  rw [hprod]
  rw [← hg]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

def countSq {I : Type*} [Fintype I] (v : I → ℂ) : ℝ :=
  ∑ i, Complex.normSq (v i)
def quad {I : Type*} [Fintype I] (Q : Matrix I I ℂ) (v : I → ℂ) : ℝ :=
  (dotProduct (star v) (Q.mulVec v)).re

theorem count_dot {I : Type*} [Fintype I] (v : I → ℂ) :
    (dotProduct (star v) v).re = countSq v := by
  unfold dotProduct countSq
  change Complex.reAddGroupHom (∑ i, star v i * v i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (star (v i) * v i).re = Complex.normSq (v i)
  simp [Complex.normSq_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]

theorem gram_read (M : Matrix F C ℂ) (v : C → ℂ) :
    countSq (M.mulVec v) = quad (Mᴴ*M) v := by
  rw [← count_dot, Matrix.star_mulVec, quad, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

theorem count_nonneg {I : Type*} [Fintype I] (v : I → ℂ) :
    0 ≤ countSq v := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem quad_add {I : Type*} [Fintype I] (A B : Matrix I I ℂ) (v : I → ℂ) :
    quad (A+B) v = quad A v + quad B v := by
  unfold quad dotProduct
  simp [Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem quad_real_smul {I : Type*} [Fintype I] (k : ℝ) (A : Matrix I I ℂ) (v : I → ℂ) :
    quad ((k : ℂ) • A) v = k*quad A v := by
  unfold quad dotProduct
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  have h (i : I) : star (v i) * (k : ℂ) * A.mulVec v i =
      (k : ℂ) * (star (v i) * A.mulVec v i) := by ring
  change (∑ i, star (v i) * (k : ℂ) * A.mulVec v i).re = _
  simp only [h, ← Finset.mul_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rfl

theorem projector_read_le [DecidableEq C] (P : Matrix C C ℂ) (v : C → ℂ)
    (hp : Pᴴ = P) (hi : P*P=P) : quad P v ≤ countSq v := by
  have hcp : (1-P)ᴴ = 1-P := by simp [hp]
  have hci : (1-P)*(1-P)=1-P := by simp [Matrix.sub_mul, Matrix.mul_sub, hi]
  have hnon : 0 ≤ quad (1-P) v := by
    have h := count_nonneg ((1-P).mulVec v)
    rw [gram_read, hcp, hci] at h
    exact h
  have hs : quad P v + quad (1-P) v = countSq v := by
    rw [← quad_add]
    have h : P+(1-P)=1 := by rw [add_comm P, sub_add_cancel]
    rw [h]
    unfold quad
    rw [Matrix.one_mulVec, count_dot]
  linarith

theorem actual_measured_norm [DecidableEq C] (k : ℝ) (E : Matrix F C ℂ)
    (A W : Matrix F F ℂ) (B P : Matrix C C ℂ) (v : C → ℂ)
    (hk : 0 ≤ k) (ha : Aᴴ=A) (hw : A*A=W) (hb : Bᴴ=B)
    (hg : B*fineGram (k : ℂ) E W*B=P) (hp : Pᴴ=P) (hi : P*P=P) :
    countSq ((measuredAdj (k : ℂ) E A B).mulVec v) ≤ k*countSq v := by
  rw [gram_read, actual_projected_gram k E A W B P ha hw hb hg, quad_real_smul]
  exact mul_le_mul_of_nonneg_left (projector_read_le P v hp hi) hk

/-- The actual fixed-e bare raw partial-polar endpoint. The true
    raw O_N† is E; metric W=EᴴE. B is the actual positive root
    inverse of W+e P on its projected support. No inverse at bare
    doublers. The common endpoint normalization is separate. -/
theorem actual_bare_partial_polar_norm [DecidableEq C]
    (E : Matrix F C ℂ) (B P : Matrix C C ℂ) (e : ℝ) (v : C → ℂ)
    (he : 0≤e) (hb : Bᴴ=B) (hp : Pᴴ=P) (hi : P*P=P)
    (hg : B*(Eᴴ*E+(e:ℂ)•P)*B=P) :
    countSq ((E*B).mulVec v)≤countSq v := by
  have hsum : B*(Eᴴ*E)*B+(e:ℂ)•(B*P*B)=P := by
    calc
      _ = B*(Eᴴ*E+(e:ℂ)•P)*B := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = P := hg
  have hpsd : 0≤quad (B*P*B) v := by
    have h := count_nonneg ((P*B).mulVec v)
    rw [gram_read, Matrix.conjTranspose_mul, hb, hp,
      Matrix.mul_assoc B P (P*B), ← Matrix.mul_assoc P P B, hi,
      ← Matrix.mul_assoc B P B] at h
    exact h
  have hq := congrArg (fun X => quad X v) hsum
  rw [quad_add, quad_real_smul] at hq
  have hnorm : countSq ((E*B).mulVec v)=quad (B*(Eᴴ*E)*B) v := by
    rw [gram_read, Matrix.conjTranspose_mul,hb,Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ E B,
      ← Matrix.mul_assoc B (Eᴴ*E) B]
  rw [hnorm]
  have hh : quad (B*(Eᴴ*E)*B) v≤quad P v := by
    linarith [mul_nonneg he hpsd]
  exact hh.trans (projector_read_le P v hp hi)

end OriginalActualProjectedGram


/- Literal finite spectral calculus for the actual stationary mass
   metric and projected Gram root of original U08. The frame is the
   actual Hermitian numerical metric eigenframe; no full ambient
   inverse needed. Analytic kernel/read locality separate. -/
namespace OriginalActualProjectedMetricRoots
open scoped Matrix ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I]

def spectral (U : Matrix I I ℂ) (d : I → ℝ) : Matrix I I ℂ :=
  U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ

theorem spectral_mul (U : Matrix I I ℂ) (a b : I→ℝ) (hU : Uᴴ*U=1) :
    spectral U a * spectral U b = spectral U (fun i => a i*b i) := by
  unfold spectral
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal (fun i => (a i : ℂ))) (Matrix.diagonal (fun i => (b i : ℂ))),
    Matrix.diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

theorem spectral_star (U : Matrix I I ℂ) (d : I→ℝ) :
    (spectral U d)ᴴ=spectral U d := by
  have hd : (Matrix.diagonal (fun i => (d i : ℂ)))ᴴ =
      Matrix.diagonal (fun i => (d i : ℂ)) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm]
  unfold spectral
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hd, Matrix.mul_assoc]

noncomputable def actualMassRoot (U : Matrix I I ℂ) (lam : I → ℝ) :=
  spectral U (fun i => Real.sqrt (lam i))

theorem actual_mass_root (U : Matrix I I ℂ) (lam : I→ℝ) (hU : Uᴴ*U=1)
    (hlam : ∀ i, 0≤lam i) :
    actualMassRoot U lam * actualMassRoot U lam = spectral U lam := by
  unfold actualMassRoot
  rw [spectral_mul U _ _ hU]
  congr 1
  funext i
  exact Real.mul_self_sqrt (hlam i)

theorem actual_mass_root_star (U : Matrix I I ℂ) (lam : I→ℝ) :
    (actualMassRoot U lam)ᴴ=actualMassRoot U lam := spectral_star _ _

def bandMask (keep : I → Bool) (i : I) : ℝ :=
  if keep i then 1 else 0
noncomputable def inverseRootWeight (lam : I→ℝ) (keep : I→Bool) (i : I) : ℝ :=
  if keep i then (Real.sqrt (lam i))⁻¹ else 0
noncomputable def actualProjectedInverseRoot (U : Matrix I I ℂ) (lam : I→ℝ) (keep : I→Bool) :=
  spectral U (inverseRootWeight lam keep)

theorem actual_band_projector (U : Matrix I I ℂ) (keep : I→Bool) (hU : Uᴴ*U=1) :
    spectral U (bandMask keep)*spectral U (bandMask keep)=spectral U (bandMask keep) := by
  rw [spectral_mul U _ _ hU]
  congr 1
  funext i
  cases h : keep i <;> simp [bandMask,h]

theorem actual_band_star (U : Matrix I I ℂ) (keep : I→Bool) :
    (spectral U (bandMask keep))ᴴ=spectral U (bandMask keep) := spectral_star _ _

theorem actual_inverse_root_star (U : Matrix I I ℂ) (lam : I→ℝ) (keep : I→Bool) :
    (actualProjectedInverseRoot U lam keep)ᴴ=actualProjectedInverseRoot U lam keep :=
  spectral_star _ _

theorem actual_projected_inverse_root_gram (U : Matrix I I ℂ) (lam : I→ℝ)
    (keep : I→Bool) (hU : Uᴴ*U=1) (hlam : ∀ i, keep i=true → 0<lam i) :
    actualProjectedInverseRoot U lam keep * spectral U lam *
      actualProjectedInverseRoot U lam keep = spectral U (bandMask keep) := by
  unfold actualProjectedInverseRoot
  rw [spectral_mul U _ _ hU,spectral_mul U _ _ hU]
  congr 1
  funext i
  cases h : keep i with
  | false => simp [inverseRootWeight,bandMask,h]
  | true =>
    simp only [inverseRootWeight,bandMask,h,if_true]
    have hs : 0<Real.sqrt (lam i) := Real.sqrt_pos.2 (hlam i h)
    calc
      _ = (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i)*Real.sqrt (lam i)) *
          (Real.sqrt (lam i))⁻¹ := by rw [Real.mul_self_sqrt (hlam i h).le]
      _ = 1 := by field_simp [hs.ne']

/-- Actual positive Hermitian numerical matrix, not an arbitrary
    separately chosen root. -/
theorem actual_psd_mass_root_exists (W : Matrix I I ℂ) (hW : W.PosSemidef) :
    ∃ A : Matrix I I ℂ, Aᴴ=A ∧ A*A=W := by
  let U : Matrix I I ℂ := hW.1.eigenvectorUnitary.val
  let lam : I→ℝ := hW.1.eigenvalues
  have hU : Uᴴ*U=1 := hW.1.eigenvectorUnitary.property.1
  have hspec : W=spectral U lam := hW.1.spectral_theorem
  exact ⟨actualMassRoot U lam, actual_mass_root_star U lam,
    (actual_mass_root U lam hU (hW.eigenvalues_nonneg)).trans hspec.symm⟩

/-- The projected root uses the support of the actual positive
    numerical G, and may bind to its physical band P from a
    restricted left inverse, not an ambient inverse. -/
theorem actual_psd_projected_inverse_root (G P R : Matrix I I ℂ)
    (hG : G.PosSemidef) (hPG : P*G=G) (hRG : R*G=P) :
    ∃ B : Matrix I I ℂ, Bᴴ=B ∧ B*G*B=P := by
  let U : Matrix I I ℂ := hG.1.eigenvectorUnitary.val
  let lam : I→ℝ := hG.1.eigenvalues
  let keep : I→Bool := fun i => decide (0<lam i)
  let P' := spectral U (bandMask keep)
  let B := actualProjectedInverseRoot U lam keep
  have hU : Uᴴ*U=1 := hG.1.eigenvectorUnitary.property.1
  have hspec : G=spectral U lam := hG.1.spectral_theorem
  have hk : ∀ i, keep i=true → 0<lam i := by
    intro i h
    exact of_decide_eq_true h
  have hB : B*G*B=P' := by
    rw [hspec]
    exact actual_projected_inverse_root_gram U lam keep hU hk
  have hBG : B*G=G*B := by
    dsimp [B,actualProjectedInverseRoot]
    rw [hspec, spectral_mul U _ _ hU, spectral_mul U _ _ hU]
    congr 1
    funext i
    exact mul_comm _ _
  have hGP' : G*P'=G := by
    rw [hspec]
    dsimp [P']
    rw [spectral_mul U _ _ hU]
    congr 1
    funext i
    by_cases hi : 0<lam i
    · simp [bandMask,keep,hi]
    · have he : lam i=0 := le_antisymm (le_of_not_gt hi) (hG.eigenvalues_nonneg i)
      simp [he]
  have hPP' : P*P'=P := by rw [← hRG,Matrix.mul_assoc,hGP']
  have hPP'' : P*P'=P' := by
    rw [← hB, hBG, ← Matrix.mul_assoc P (G*B) B, ← Matrix.mul_assoc P G B, hPG]
  exact ⟨B,actual_inverse_root_star U lam keep,hB.trans (hPP''.symm.trans hPP')⟩

section Rectangular
variable {F C : Type*} [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]

def physicalMetricGram (k : ℝ) (E : Matrix F C ℂ) (W : Matrix F F ℂ) : Matrix C C ℂ :=
  (k:ℂ) • (Eᴴ*W*E)

omit [DecidableEq C] in
theorem actual_metric_gram_psd (k : ℝ) (E : Matrix F C ℂ) (W : Matrix F F ℂ)
    (hk : 0≤k) (hW : W.PosSemidef) : (physicalMetricGram k E W).PosSemidef := by
  obtain ⟨A,ha,hA⟩ := actual_psd_mass_root_exists W hW
  let X : Matrix F C ℂ := (Real.sqrt k : ℂ) • (A*E)
  have hX : Xᴴ*X=physicalMetricGram k E W := by
    unfold X physicalMetricGram
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, ha,
      Matrix.smul_mul,Matrix.mul_smul]
    simp only [Complex.star_def,Complex.conj_ofReal,smul_smul,← Complex.ofReal_mul,
      Real.mul_self_sqrt hk]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A A E, hA]
  rw [← hX]
  exact Matrix.posSemidef_conjTranspose_mul_self X

omit [DecidableEq F] [DecidableEq C] in
theorem actual_metric_gram_support (k : ℝ) (E : Matrix F C ℂ) (W : Matrix F F ℂ)
    (P : Matrix C C ℂ) (hp : Pᴴ=P) (hEP : E*P=E) :
    P*physicalMetricGram k E W=physicalMetricGram k E W := by
  have h : P*Eᴴ=Eᴴ := by
    have g := congrArg Matrix.conjTranspose hEP
    rwa [Matrix.conjTranspose_mul,hp] at g
  unfold physicalMetricGram
  rw [Matrix.mul_smul, ← Matrix.mul_assoc P (Eᴴ*W) E,
    ← Matrix.mul_assoc P Eᴴ W, h]

theorem actual_metric_gram_root_exists (k : ℝ) (E : Matrix F C ℂ) (W : Matrix F F ℂ)
    (P R : Matrix C C ℂ) (hk : 0≤k) (hW : W.PosSemidef)
    (hp : Pᴴ=P) (hEP : E*P=E) (hR : R*physicalMetricGram k E W=P) :
    ∃ B : Matrix C C ℂ, Bᴴ=B ∧ B*physicalMetricGram k E W*B=P :=
  actual_psd_projected_inverse_root _ P R (actual_metric_gram_psd k E W hk hW)
    (actual_metric_gram_support k E W P hp hEP) hR
end Rectangular

end OriginalActualProjectedMetricRoots


/- Original U08 actual conditional paired stationary mass amplitude
   and mixed projected carrier read. Finite second-jet square and
   exact wave subtraction; actual same conditional moments/Return
   coefficients supplied by original source, no independent measure. -/
namespace OriginalActualMassSquareAlignment
open scoped BigOperators
variable {I : Type*} [Fintype I]

def qnorm (v : I→ℂ) : ℝ := ∑ i, Complex.normSq (v i)
def realInner (v w : I→ℂ) : ℝ := ∑ i, (v i * (starRingEnd ℂ) (w i)).re

theorem realInner_symm (v w : I→ℂ) :
    realInner v w=realInner w v := by
  unfold realInner
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem qnorm_sub (v w : I→ℂ) :
    qnorm (fun i => v i-w i)=qnorm v+qnorm w-2*realInner v w := by
  unfold qnorm realInner
  simp only [Complex.normSq_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.mul_sum]

/-- X_0=t_0 equals the actual normalized principal residue.
The actual deterministic isometry supplies the second-jet
condition 2 Re<t_2,t_0>+||t_1||²=0. -/
theorem actual_second_jet_alignment (t0 t1 t2 x1 x2 : I→ℂ)
    (hisom : 2*realInner t2 t0+qnorm t1=0) :
    2*(realInner t0 x2+realInner t1 x1+realInner t2 t0) =
      2*realInner t0 x2+qnorm x1-qnorm (fun i => x1 i-t1 i) := by
  rw [qnorm_sub,realInner_symm x1 t1]
  linarith

/-- The actual scalar formula uses the full mixed read P Y and
   ORIGINAL raw mass square substitution, including separate
   wave and same W_hat endpoint corrections. -/
theorem actual_scalar_mass_wave_alignment (beta bX braw bmix u loss z Qfine Qcoarse err wave read : ℝ)
    (hb : beta≠0) (hraw : braw=2*bX+u)
    (hmix : 2*bmix=braw-loss)
    (hz : z= -2*bX/beta+wave)
    (hread : read=bmix/beta+z+Qfine-Qcoarse+err) :
    z-2*read =
      -u/beta+loss/beta-2*(Qfine-Qcoarse)-wave-2*err := by
  rw [hread,hz]
  field_simp [hb]
  linarith

end OriginalActualMassSquareAlignment

#print axioms OriginalActualProjectedGram.actual_bare_partial_polar_norm
#print axioms OriginalActualProjectedMetricRoots.actual_metric_gram_psd
#print axioms OriginalActualProjectedMetricRoots.actual_metric_gram_support
#print axioms OriginalActualProjectedMetricRoots.actual_metric_gram_root_exists
#print axioms OriginalActualMassSquareAlignment.realInner_symm
#print axioms OriginalActualMassSquareAlignment.qnorm_sub
#print axioms OriginalActualMassSquareAlignment.actual_second_jet_alignment
#print axioms OriginalActualMassSquareAlignment.actual_scalar_mass_wave_alignment
