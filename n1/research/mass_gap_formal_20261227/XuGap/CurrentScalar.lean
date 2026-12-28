import XuGap.HookPair
import XuGap.SeparatedSite

/-!
# The two scalar components of the current multiplet

The normalized anomaly includes its scalar offset. Its conjugate uses
the transposed derivative and the undotted chiral charge. Multiplication
by either offset commutes with every charge.
-/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {V τ : Type*} [AddCommGroup V] [Module ℂ V]

structure CurrentScalar (R : HookFrame V) (s : V) (c : ℂ) : Prop where
  nonzero : c ≠ 0
  closed : ∀ j, R.bar j s = 0
  divergence : ∀ i, R.bar 1 (R.J i 0) - R.bar 0 (R.J i 1) = c • R.Q i s
  commute : ∀ j i k v, R.bar j (R.d i k v) = R.d i k (R.bar j v)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} (F : PointMultiplet G V τ)

theorem PointMultiplet.closed_X (i : Fin 2) : F.bar i F.X = 0 := by
  apply F.detects
  intro f t
  cases t <;> simp only [F.hbar,F.hX,Bool.not_true,Bool.not_false,if_true,
    Bool.false_eq_true,if_false,map_zero]
  unfold anomaly
  rw [map_add,map_smul,map_smul,(F.fz f).dotted_scalar]
  simp only [Superalgebra.dotted,rotatedAction_one,smul_zero,add_zero]

theorem PointMultiplet.closed_star (i : Fin 2) : F.Q i F.Xstar = 0 := by
  apply F.detects
  intro f t
  cases t <;> simp only [F.hQ,F.hStar,Bool.not_true,Bool.not_false,if_true,
    Bool.false_eq_true,if_false,map_zero]
  unfold anomaly
  rw [map_add,map_smul,map_smul,(F.fz f).antichiral]
  simp only [Superalgebra.undotted,rotatedAction_one,smul_zero,add_zero]

def PointMultiplet.chiralScalar := F.cX⁻¹ • F.X

def PointMultiplet.conjugateScalar := (conj F.cX)⁻¹ • F.Xstar

theorem PointMultiplet.right_scalar (hc : F.cX ≠ 0) :
    CurrentScalar F.rightHook F.chiralScalar F.cX where
  nonzero := hc
  closed i := by
    change F.bar i (F.cX⁻¹ • F.X) = 0
    rw [map_smul,F.closed_X,smul_zero]
  divergence i := by
    change F.bar 1 (F.J i 0) - F.bar 0 (F.J i 1) = F.cX • F.Q i (F.cX⁻¹ • F.X)
    rw [map_smul,smul_inv_smul₀ hc,F.anomaly_eq]
  commute j i k v := by
    apply F.detects
    intro f t
    change F.smear f t (F.bar j (F.deriv i k v)) = F.smear f t (F.deriv i k (F.bar j v))
    simp only [F.hbar,F.hd,G.dotted_deriv]

theorem PointMultiplet.left_scalar (hc : F.cX ≠ 0) :
    CurrentScalar F.leftHook F.conjugateScalar (conj F.cX) where
  nonzero := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hc
  closed i := by
    change F.Q i ((conj F.cX)⁻¹ • F.Xstar) = 0
    rw [map_smul,F.closed_star,smul_zero]
  divergence i := by
    change F.Q 1 (F.J 0 i) - F.Q 0 (F.J 1 i) =
      (conj F.cX) • F.bar i ((conj F.cX)⁻¹ • F.Xstar)
    have h : conj F.cX ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hc
    rw [map_smul,smul_inv_smul₀ h,F.adj_eq]
  commute j i k v := by
    apply F.detects
    intro f t
    change F.smear f t (F.Q j (F.deriv k i v)) = F.smear f t (F.deriv k i (F.Q j v))
    simp only [F.hQ,F.hd,G.undotted_deriv]

#print axioms XuGap.PointMultiplet.closed_X
#print axioms XuGap.PointMultiplet.closed_star
#print axioms XuGap.PointMultiplet.right_scalar
#print axioms XuGap.PointMultiplet.left_scalar
end XuGap
