import ChargeLimit.VacuumBounds
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! One shear suffices to test invariance of every translation-fixed
vector. Only compact word differences are required. -/
noncomputable section
open Paper Matrix
open scoped InnerProductSpace
namespace ChargeLimit.GNS
open Physical Frames

def ShearTest (m : Word → ℂ) : Prop :=
  ∀ w, CompactWord w → Vanishes m (motion 0 (Pauli.shear 1) (ket w) - ket w)

end ChargeLimit.GNS
namespace ChargeLimit.Vacua
open Physical Frames Ordered GNS GNS.Realization
variable {T : QuantumTheory} (W : SectorBase T)

def Scalars : Prop := ∀ a A (x : Fixed W), T.poincare a A x = x

lemma spin_projection (A : Spin) (x : T.H) :
    (project W (T.poincare 0 A x) : T.H) = T.poincare 0 A (project W x) := by
  let y : Fixed W := ⟨_,spin_fixed W A (project W x)⟩
  suffices he : project W (T.poincare 0 A x) = y from congrArg Subtype.val he
  apply ext_inner_right ℂ
  intro z
  let u : Fixed W := ⟨_,spin_fixed W A⁻¹ z⟩
  have hu : T.poincare 0 A u = z := by
    change T.poincare 0 A (T.poincare 0 A⁻¹ z) = _
    rw [← spin_mul W,mul_inv_cancel,W.poincare_one]
    rfl
  change ⟪(translations W).P _,z⟫_ℂ = ⟪T.poincare 0 A (project W x),(z:T.H)⟫_ℂ
  rw [(translations W).P_inner,← hu,LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map]
  exact ((translations W).P_inner x u).symm

lemma shear_vacuum (h : ShearTest (vacuumNumber (kinBase W))) (x : Fixed W) :
    T.poincare 0 (Pauli.shear 1) x = x := by
  let A := Pauli.shear 1
  let U := (T.poincare 0 A).toContinuousLinearEquiv.toContinuousLinearMap
  let B := (U.comp (Fixed W).subtypeL) - (Fixed W).subtypeL
  have he : B.ker = ⊤ := by
    apply fixed_span W (isClosed_eq B.continuous continuous_const)
    intro w hw
    have ht := vanishes_zero W (h w hw)
    rw [map_sub,map_sub,sub_eq_zero,Realization.move,evaluation_ket] at ht
    change U (projectedWord W w) - (projectedWord W w:T.H) = 0
    apply sub_eq_zero.mpr
    exact (spin_projection W A _).symm.trans (congrArg Subtype.val ht)
  exact sub_eq_zero.mp (show U x - (x:T.H) = 0 from (show x ∈ B.ker by rw [he]; trivial))

lemma any_shear (h : ShearTest (vacuumNumber (kinBase W))) (z : ℂ) (x : Fixed W) :
    T.poincare 0 (Pauli.shear z) x = x := by
  by_cases hz : z = 0
  · rw [hz,shear_zero,W.poincare_one]; rfl
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  have hn : t ≠ 0 := by rintro rfl; simp [← ht] at hz
  let A := boost t hn
  let u : Fixed W := ⟨_,spin_fixed W A⁻¹ x⟩
  have hu : T.poincare 0 A u = x := by
    change T.poincare 0 A (T.poincare 0 A⁻¹ x) = _
    rw [← spin_mul W,mul_inv_cancel,W.poincare_one]
    rfl
  have he : A * Pauli.shear 1 = Pauli.shear z * A := by
    rw [show A = boost t hn from rfl,contract_shear,ht,mul_one]
  have hh := spin_mul W A (Pauli.shear 1) u
  rwa [he,spin_mul W,shear_vacuum W h,hu] at hh

lemma test_of_fixed (h : ∀ x : Fixed W, T.poincare 0 (Pauli.shear 1) x = x) :
    ShearTest (vacuumNumber (kinBase W)) := by
  intro w _
  have he := all_costs W (motion 0 (Pauli.shear 1) (ket w) - ket w)
  have hz (x : T.H) : project W (T.poincare 0 (Pauli.shear 1) x) = project W x :=
    Subtype.ext ((spin_projection W _ _).trans (h _))
  rw [map_sub,map_sub,Realization.move,hz,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at he
  intro ε hε
  obtain ⟨_,⟨d,hd,rfl⟩,ht⟩ := he.exists_between hε
  exact ⟨_,hd,ht.2⟩

theorem scalars_iff : Scalars W ↔ ShearTest (vacuumNumber (kinBase W)) := by
  refine ⟨fun h => test_of_fixed W (h _ _),?_⟩
  intro h a A x
  have hl (z : ℂ) (y : Fixed W) : T.poincare 0 (lower z) y = y := by
    apply (T.poincare 0 Pauli.swap).injective
    rw [← spin_mul W,lower_swap,spin_mul W]
    exact any_shear W h (-z) ⟨_,spin_fixed W Pauli.swap y⟩
  have he (B : Spin) (hb : B.val 1 0 ≠ 0) : T.poincare 0 B x = x := by
    rw [three_shears B hb,spin_mul W,spin_mul W,any_shear W h,hl,any_shear W h]
  have ha : T.poincare 0 A x = x := by
    by_cases hc : A.val 1 0 = 0
    · have h' := he _ (lower_nonzero A hc)
      rw [spin_mul W] at h'
      exact (hl 1 ⟨_,spin_fixed W A x⟩).symm.trans h'
    exact he A hc
  have hb := W.poincare_mul a 0 1 A
  simp only [WithLp.ofLp_zero,mulVec_zero,WithLp.toLp_zero,add_zero,one_mul] at hb
  rw [hb]
  change T.poincare a 1 (T.poincare 0 A x) = _
  rw [ha]
  exact x.property a

end ChargeLimit.Vacua
