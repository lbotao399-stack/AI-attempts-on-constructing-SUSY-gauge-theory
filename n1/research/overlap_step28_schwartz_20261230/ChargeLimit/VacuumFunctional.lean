import ChargeLimit.Current
import ChargeLimit.Balance
import ChargeLimit.UnitTile
import ChargeLimit.Leibniz

/-! A vacuum anticommutator as a distribution on a single marked
field. The cutoff and both vectors are fixed, so weak temperedness
suffices. -/
noncomputable section
open Paper MeasureTheory
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Cells
variable {T : QuantumTheory}

def expectation (V : Kinematics T) : Op T →ₗ[ℂ] ℂ where
  toFun A := ⟪(vacuum V:T.H),(A (vacuum V):T.H)⟫_ℂ
  map_add' _ _ := inner_add_right _ _ _
  map_smul' _ _ := inner_smul_right _ _ _

def anti (V : Kinematics T) (J : Op T) : Op T →ₗ[ℂ] ℂ where
  toFun A := expectation V (δ J A (-1))
  map_add' _ _ := by rw [δ_add,map_add]
  map_smul' _ _ := by rw [δ_scale,map_smul]; rfl

lemma anti_eq (V : Kinematics T) (J A : Op T) :
    anti V J A = expectation V (A * J + J * A) := by
  change expectation V (J * A - (-1:ℂ) • (A * J)) = _
  rw [map_sub,map_smul,neg_one_smul,sub_neg_eq_add,map_add,add_comm]

lemma anti_continuous (W : IsWightman T) {J J' : Op T} (hJ : Adj J J') (l : Paper.Field) :
    Continuous fun f => anti (kin W) J (T.field l f) := by
  let Ω := vacuum (kin W)
  have he (f : Test) : anti (kin W) J (T.field l f) =
      ⟪(Ω:T.H),(T.field l f (J Ω):T.H)⟫_ℂ + ⟪(J' Ω:T.H),(T.field l f Ω:T.H)⟫_ℂ := by
    rw [anti_eq,map_add,hJ _ _]
    rfl
  simp only [he]
  exact (W.tempered l Ω (J Ω)).add (W.tempered l (J' Ω) Ω)

def observe (W : IsWightman T) {J J' : Op T} (hJ : Adj J J') (l : Paper.Field) :
    Test →L[ℂ] ℂ where
  toFun f := anti (kin W) J (T.field l f)
  map_add' f g := by
    have he : T.field l (f+g) = T.field l f + T.field l g := by
      apply LinearMap.ext
      intro u
      simpa using W.linear l 1 f g u
    rw [he,map_add]
  map_smul' a f := by
    have he : T.field l (a • f) = a • T.field l f :=
      LinearMap.ext fun u => field_smul (kin W) l a f u
    rw [he,map_smul]
    rfl
  cont := anti_continuous W hJ l

lemma star_scale (V : Kinematics T) (z y : ℂ) (μ α : Fin 4) (f : Test) (b : ℂ) :
    currentStar T z y μ α (b • f) = star b • currentStar T z y μ α f := by
  have hs : mirror (b • f) = star b • mirror f := by ext x; simp [star_mul']
  have he (l : Paper.Field) :
      T.field l (star b • mirror f) = star b • T.field l (mirror f) :=
    LinearMap.ext fun u => field_smul V l _ _ u
  simp only [currentStar,dagger,hs,he,Finset.smul_sum,smul_smul]
  iterate 4
    apply Finset.sum_congr rfl
    intro _ _
  rw [mul_comm (star b),mul_assoc _ _ (star b)]

lemma mirror_mass (f : Test) : (∫ x, mirror f x) = star (∫ x, f x) := by
  exact integral_conj (f:=⇑f)

lemma no_mass (f : Test) :
    (∫ x, (f - (∫ u, f u) • tile standard) x) = 0 := by
  simp only [sub_apply,smul_apply,smul_eq_mul]
  rw [integral_sub f.integrable ((tile standard).integrable.const_mul _),
    integral_const_mul,tile_integral,mul_one,sub_self]

end ChargeLimit.Physical.Cells
