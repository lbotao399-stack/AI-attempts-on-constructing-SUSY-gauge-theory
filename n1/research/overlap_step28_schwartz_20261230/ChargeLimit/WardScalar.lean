import ChargeLimit.WardPair
import ChargeLimit.WardReading

/-! Reconstruction on the two-point table alone. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent)
open Physical.Frames (coefficient block kernel expand)
variable {z y : ℂ} {α : Fin 4}
variable {f h : Test} (hh : HasCompactSupport (⇑h)) (hf : HasCompactSupport (⇑f))

def amplitude (D : Data) (z y : ℂ) (α : Fin 4) (a : Paper.Field)
    (hh : HasCompactSupport (⇑h)) (hf : HasCompactSupport (⇑f)) :=
  -Complex.I * evaluate (lorentzRows z y) α (first a) (trial hh hf) D

theorem amplitude_eq (W : IsWightman T) (z y : ℂ) (α : Fin 4) (a : Paper.Field) :
    amplitude (sector T) z y α a hh hf =
      ⟪T.vacuum,(T.field a h (divCurrent T z y α f (vacuum (kin W))) : T.H)⟫_ℂ := by
  rw [amplitude,evaluated _ _ _ _ W,spin_pair hh hf W,← mul_assoc,neg_mul,I_mul_I,
    neg_neg,one_mul]

lemma mirrored (hh : HasCompactSupport (⇑h)) : HasCompactSupport (⇑(mirror h)) := by
  change IsCompact (tsupport (mirror h))
  rwa [mirror_support]

def pairing (D : Data) (z y : ℂ) (α : Fin 4) (b : Paper.Field)
    (hh : HasCompactSupport (⇑h)) (hf : HasCompactSupport (⇑f)) :=
  ∑ a, conjugation b a * amplitude D z y α a (mirrored hh) hf

theorem pairing_eq (W : IsWightman T) (z y : ℂ) (α : Fin 4) (b : Paper.Field) :
    pairing (sector T) z y α b hh hf =
      ⟪(T.field b h (vacuum (kin W)):T.H),
        (divCurrent T z y α f (vacuum (kin W)):T.H)⟫_ℂ := by
  rw [(Physical.field_adj (kin W) b h).symm]
  simp only [pairing,amplitude_eq _ _ W,Physical.dagger,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul,inner_sum,inner_smul_right,Physical.vacuum]

end ChargeLimit.LatticeWard
