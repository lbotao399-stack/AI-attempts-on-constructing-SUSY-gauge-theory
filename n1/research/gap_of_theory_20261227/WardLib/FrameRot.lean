import WardDag.StarDescent
import GoT.Stmt.RotationCovariance

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT.FrameRot
open Theory

variable {L : Type*} [AddCommGroup L] [Module ℂ L]

/-- contraction of the displacement slot -/
def ct (η : Fin 4 → ℂ) (X : Fin 4 → L) : L := ∑ ν, η ν • X ν

/-- If `Y` is the rotated `X` in bispinor components, contraction with `η` moves `η` to `η'`. -/
theorem contr (X Y : Fin 4 → L) (k z : ℂ) (A B : SL2) (hA : A.1 = !![z, 0; 0, z⁻¹]) (η η' : Fin 4 → ℂ)
    (h : eucC η' = A.1 * eucC η * B.1ᵀ)
    (hX : ∀ α α', ∑ ν, tm ν α α' • Y ν = (k * (A⁻¹).1 α α) • ∑ γ, (B⁻¹).1 α' γ • ∑ ν, tm ν α γ • X ν) :
    ct η Y = k • ct η' X := by
  have hs : k • ct η' X = ct η' fun ν => k • X ν := by simp [ct, Finset.smul_sum, smul_comm k]
  rw [hs, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  have e α α' := congrArg ℓ (hX α α')
  have hi : (A⁻¹).1 = !![z⁻¹, 0; 0, z] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, hA, Matrix.adjugate_fin_two_of]; simp
  have hBi : (B⁻¹).1 = !![B.1 1 1, -B.1 0 1; -B.1 1 0, B.1 0 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have f α α' := congrFun (congrFun h α) α'
  rw [hA] at f
  rw [hi, hBi] at e
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  have f00 := f 0 0
  have f01 := f 0 1
  have f10 := f 1 0
  have f11 := f 1 1
  clear e f hX h hs
  simp only [eucC, tm, pauli, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.transpose_apply, map_add, map_smul, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply, reduceIte, one_ne_zero, zero_ne_one,
    Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, I_mul_I, map_neg]
    at e00 e01 e10 e11 f00 f01 f10 f11
  simp only [ct, Fin.sum_univ_four, map_sub, map_add, map_smul, smul_eq_mul]
  linear_combination (exp := 1) ((η 0 + I * η 3) / 2) * e00 + ((I * η 1 - η 2) / 2) * e01 +
    ((I * η 1 + η 2) / 2) * e10 + ((η 0 - I * η 3) / 2) * e11 -
    k * (((ℓ (X 0) + I * ℓ (X 3)) / 2) * f00 + ((I * ℓ (X 1) - ℓ (X 2)) / 2) * f01 +
    ((I * ℓ (X 1) + ℓ (X 2)) / 2) * f10 + ((ℓ (X 0) - I * ℓ (X 3)) / 2) * f11) +
    (η 1 * ℓ (Y 1) + η 3 * ℓ (Y 3) - k * η' 1 * ℓ (X 1) - k * η' 3 * ℓ (X 3)) * Complex.I_sq

variable {T : Theory}

theorem bi_eq (X : Fin 4 → T.L) (α α') : T.bi X α α' = ∑ ν, tm ν α α' • X ν := rfl

/-- `ā` moves as a vector, with one extra unit `z`. -/
theorem abar_rot (hR : Stmt.RotationCovariance) (hT : Core T) (z : ℂ) (A B : SL2) (hA : A.1 = !![z, 0; 0, z⁻¹]) (β β') :
    ∑ ν, tm ν β β' • T.rot (A, B) (T.abar ν) =
      (z * (A⁻¹).1 β β) • ∑ γ, (B⁻¹).1 β' γ • ∑ ν, tm ν β γ • T.abar ν := by
  have hi : (A⁻¹).1 = !![z⁻¹, 0; 0, z] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, hA, Matrix.adjugate_fin_two_of]; simp
  have ab (α γ) : ∑ ν, tm ν α γ • T.abar ν = (3 / (2 * T.r * T.a)) • T.δ 1 (T.bi T.R α γ) := by
    simp only [Theory.abar, Theory.bi, map_sum, map_smul, Finset.smul_sum, smul_comm (3 / (2 * T.r * (T.a : ℂ)))]
  have l : ∑ ν, tm ν β β' • T.rot (A, B) (T.abar ν) = T.rot (A, B) (∑ ν, tm ν β β' • T.abar ν) := by
    simp only [map_sum, map_smul]
  rw [l, ab, map_smul, (hR T hT A B _).2.1, hT.R_vector]
  simp only [ab]
  have d : (A⁻¹).1 1 0 = 0 ∧ (A⁻¹).1 1 1 = z ∧ (A⁻¹).1 0 1 = 0 := by rw [hi]; simp
  fin_cases β <;>
  · simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, d.1, d.2.1, d.2.2, map_add, map_smul]
    module

/-- **N13 for one pair of unitary matrices**: `Z'` is equivariant with the weight claimed. -/
theorem zD_rot (hR : Stmt.RotationCovariance) (hD : Ward.StarDescent) (hT : Core T) {N M : ℕ}
    (S : T.ShortDistance N M) (hN : 8 ≤ N) (hM : 8 ≤ M) (b) (hb : T.IsPrimitive b) (z : ℂ) (A B : SL2)
    (hA : A.1 = !![z, 0; 0, z⁻¹]) (uA : A.1 ∈ unitary M2) (uB : B.1 ∈ unitary M2) (s : ℝ) (w w' η η' : E4)
    (hw : euc w' = A.1 * euc w * B.1ᵀ) (hη : euc η' = A.1 * euc η * B.1ᵀ) (β β') :
    T.rot (A, B) (T.bi (fun μ => Theory.zD S b μ s w η) β β') =
      (z ^ 2 * (A⁻¹).1 β β) • ∑ γ, (B⁻¹).1 β' γ • T.bi (fun μ => Theory.zD S b μ s w' η') β γ := by
  have ha := (hD T hT).1
  let D (V W : T.L) := S.dAt V W s w
  let D' (V W : T.L) := S.dAt V W s w'
  have sm (x x' : E4) (h : euc x' = A.1 * euc x * B.1ᵀ) (c : ℝ) : euc (c • x') = A.1 * euc (c • x) * B.1ᵀ := by
    have (y : E4) : euc (c • y) = (c : ℂ) • euc y := by
      simp only [euc, Finset.smul_sum, smul_smul, PiLp.smul_apply, smul_eq_mul, ofReal_mul]
    rw [this, this, h]; simp
  have cov V W (hV : V ∈ T.dim N) (hW : W ∈ T.dim M) :
      T.rot (A, B) (S.dAt V W s w) = S.dAt (T.rot (A, B) V) (T.rot (A, B) W) s w' := by
    refine (S.covariant A B uA uB _ _ _ _ (sm _ _ hw _) ?_ V hV W hW).2.symm
    rw [← neg_smul, ← neg_smul]; exact sm _ _ hw _
  have dn {k : ℕ} (hk : k ≤ N) {V} (h : V ∈ T.dim k) := hT.dim_mono hk h
  have dm {k : ℕ} (hk : k ≤ M) {V} (h : V ∈ T.dim k) := hT.dim_mono hk h
  have fφ : T.rot (A, B) T.φb = T.φb := (hT.φ_scalar _).2
  have hηC : eucC (fun ν => (η' ν : ℂ)) = A.1 * eucC (fun ν => (η ν : ℂ)) * B.1ᵀ := hη
  -- the two contracted fields
  have ca := contr T.abar (fun ν => T.rot (A, B) (T.abar ν)) z z A B hA _ _ hηC (abar_rot hR hT z A B hA)
  have cb := contr (fun ν => ∑ δ, (B⁻¹).1 β' δ • T.bi (b ν) β δ) (fun ν => T.rot (A, B) (T.bi (b ν) β β'))
    (z ^ 2 * (A⁻¹).1 β β) z A B hA _ _ hηC (fun α α' => by
      have e := hb.2 z A B hA α α' β β'
      have l (α γ δ) : T.bi2 b α γ β δ = ∑ ν, tm ν α γ • T.bi (b ν) β δ := by
        simp only [Theory.bi2, Theory.bi, Finset.smul_sum, smul_smul]
      simp only [l, map_sum, map_smul] at e
      rw [e]
      simp only [Fin.sum_univ_two, Fin.sum_univ_four]
      module)
  have ea := abar_rot hR hT z A B hA β β'
  have form (w η : E4) (γ) : T.bi (fun μ => Theory.zD S b μ s w η) β γ = ((s / 2 : ℝ) : ℂ) •
      (S.dAt (ct (fun ν => (η ν : ℂ)) fun ν => T.bi (b ν) β γ) T.φb s w -
        S.dAt T.φb (ct (fun ν => (η ν : ℂ)) fun ν => T.bi (b ν) β γ) s w +
        S.dAt (ct (fun ν => (η ν : ℂ)) T.abar) (T.bi T.abar β γ) s w +
        S.dAt (T.bi T.abar β γ) (ct (fun ν => (η ν : ℂ)) T.abar) s w) := by
    simp only [Theory.zD, Theory.bi, ct, ShortDistance.dAt, map_sum, map_smul, map_add, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.add_apply, Fin.sum_univ_four, ofReal_mul]
    module
  have mb (η : Fin 4 → ℂ) (γ) : ct η (fun ν => T.bi (b ν) β γ) ∈ T.dim 8 :=
    Submodule.sum_mem _ fun ν _ => Submodule.smul_mem _ _ <|
      Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (hb.1 ν μ).1
  have ma (η : Fin 4 → ℂ) : ct η T.abar ∈ T.dim 7 :=
    Submodule.sum_mem _ fun ν _ => Submodule.smul_mem _ _ (ha ν).1
  have mab (γ) : T.bi T.abar β γ ∈ T.dim 7 :=
    Submodule.sum_mem _ fun ν _ => Submodule.smul_mem _ _ (ha ν).1
  have φd := hT.φ_dim.2
  have rc (X : Fin 4 → T.L) (η : Fin 4 → ℂ) : T.rot (A, B) (ct η X) = ct η fun ν => T.rot (A, B) (X ν) := by
    simp only [ct, map_sum, map_smul]
  have ea' : T.rot (A, B) (T.bi T.abar β β') = (z * (A⁻¹).1 β β) • ∑ γ, (B⁻¹).1 β' γ • T.bi T.abar β γ := by
    simp only [Theory.bi, map_sum, map_smul]; exact ea
  have cb' : ct (fun ν => (η' ν : ℂ)) (fun ν => ∑ δ, (B⁻¹).1 β' δ • T.bi (b ν) β δ) =
      ∑ δ, (B⁻¹).1 β' δ • ct (fun ν => (η' ν : ℂ)) fun ν => T.bi (b ν) β δ := by
    simp only [ct, Fin.sum_univ_two, Fin.sum_univ_four]; module
  rw [form, map_smul]
  simp only [map_add, map_sub]
  rw [cov _ _ (dn hN (mb _ _)) (dm (by omega) φd), cov _ _ (dn (by omega) φd) (dm hM (mb _ _)),
    cov _ _ (dn (by omega) (ma _)) (dm (by omega) (mab _)), cov _ _ (dn (by omega) (mab _)) (dm (by omega) (ma _)),
    rc, rc, cb, ca, cb', ea', fφ]
  simp only [form, ShortDistance.dAt, map_sum, map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Fin.sum_univ_two]
  module
end GoT.FrameRot
