import XuGap.DottedCopy

/-!
# Symmetric-power coordinates of the odd left scalars

For each degree n and each coefficient i, the multiplicity vector
determines a map from the whole symmetric power to the point space.
The expansion includes every weight. The input has no choice of
primitive and makes no reference to collisions or the spectrum of H.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)
variable {P : PointParity R} {W : PointRotation (F.rightHook.q (spinUnit 1))}
  (h : R.Weights) (D : LeftCasimir P W)

def dottedBasis (n : ℕ) (i : Fin (n+1)) : SpinSlots 1 (n+1) := Pi.single (0,i) 1

structure DottedContent (D : LeftCasimir P W) where
  op : Module.End ℂ V
  rotate : ∀ g s, op (R.act g s) = R.act g (op s)
  blocks : ∀ n, Fin (n+1) → V →ₗ[ℂ] SpinSlots 1 (n+1) →ₗ[ℂ] V
  covariant : ∀ n i s, PureDotted R (blocks n i s)
  parity : ∀ n i s x, P.sign (blocks n i s x) = -blocks n i s x
  casimir : ∀ n i s x, op (blocks n i s x) =
    (((n:ℂ)/2)*((n:ℂ)/2+1)) • blocks n i s x
  finite : ∀ s, D.op s = 0 → P.sign s = -s →
    ∃ N : ℕ, ∀ k ≥ N, s = ∑ n ∈ Finset.range k, ∑ i, blocks n i s (dottedBasis n i)

def dottedStretch (n : ℕ) (a : ℂ) : Module.End ℂ (SpinSlots 1 (n+1)) where
  toFun v i := a^(n-i.2.val) * (a⁻¹)^i.2.val * v i
  map_add' v w := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp; ring

theorem dottedStretch_power (a : ℂ) (n : ℕ) (u : WeylPair) :
    dottedStretch n a (dottedMonomial n u) = dottedMonomial n (longSpin a⁻¹ u) := by
  ext i
  simp [dottedStretch,dottedMonomial,longSpin,mul_pow]
  ring

theorem dottedStretch_slot (a : ℂ) (n : ℕ) (i : Fin (n+1)) :
    dottedStretch n a (dottedBasis n i) =
      (a^(n-i.val) * (a⁻¹)^i.val) • dottedBasis n i := by
  ext j
  by_cases e : j = (0,i)
  · subst j
    simp [dottedBasis,dottedStretch]
  simp [dottedBasis,dottedStretch,Pi.single_apply,e]

#print axioms XuGap.dottedStretch_power
#print axioms XuGap.dottedStretch_slot

end XuGap
