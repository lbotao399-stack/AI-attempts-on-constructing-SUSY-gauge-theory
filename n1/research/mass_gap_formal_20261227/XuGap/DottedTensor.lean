import XuGap.DottedPowers

/-!
# Boost estimates start from ordinary tensor covariance

An irreducible copy carries a single parity. No weight bound or
low-energy estimate is required in the definition.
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

variable {C} {p : Bool} {v w : V}

variable [MeasurableSpace Λ] {A₀ : SpinKinematics Z.action} {u y' : WeylPair}
    {n : ℕ} {D : SpinSlots 1 (n+1) →ₗ[ℂ] V}

def SpinKinematics.alignedRays (A₀ : SpinKinematics Z.action) :=
  ∀ u, spinRay u 0 = 1 → ∃ v, ∃ T : SpinFrame Z u v, T.spinAligned A₀

structure DottedTensor (C : MultipletChart Z F) (A₀ : SpinKinematics Z.action)
    (p : Bool) (D : SpinSlots 1 (n+1) →ₗ[ℂ] V) : Prop where
  parity : ∀ t, C.HasParity p (D t)
  form : ∀ g d, C.contravariant g (D (dottedMonomial n d))
    (D (dottedMonomial n (dottedMap (A₀.matrix g) d)))

variable (h : DottedTensor C A₀ p D)

include h in
theorem DottedTensor.scaled {E : ℝ} {g : Λ}
    (k : boostFactor E (1/2) • A₀.matrix g u = y') :
    PointTurn C g (boostFactor E (n/2)) (D (dottedMonomial n (conj u)))
      (D (dottedMonomial n (conj y'))) := by
  intro a b
  rw [dottedPower_scaled n k,map_smul,C.point_scale,← h.form _ _ a b]

include h in
theorem DottedTensor.frames (a : A₀.alignedRays) (z : ℂ) :
    ∃ (u v : WeylPair) (T : SpinFrame Z u v) (f : V),
      spinRay u = unitNull z ∧ C.HasParity p f ∧
        T.component C (n/2) (D (extremal 1 (n+1) z)) f := by
  let c := (Real.sqrt (nullChart z 0))⁻¹
  have t := (nullChart_future z).1
  have g : spinRay ((c:ℂ) • spinLine z) = unitNull z := by
    rw [spinRay_scale,spinRay_line,show c^2 = (nullChart z 0)⁻¹ by
      unfold c; rw [inv_pow,Real.sq_sqrt t.le]]
    rfl
  obtain ⟨v,T,hT⟩ := a ((c:ℂ) • spinLine z) (by rw [g,unitNull_time])
  let y := (c:ℂ)⁻¹ • v
  refine ⟨_,v,T,D (dottedMonomial n (conj y)),g,h.parity _,?_⟩
  rw [← dottedMonomial_line]
  intro E
  have b := hT.scaled (c:ℂ)⁻¹ E
  rw [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (by unfold c; positivity : c ≠ 0))] at b
  exact h.scaled b

#print axioms XuGap.DottedTensor.scaled
#print axioms XuGap.DottedTensor.frames

end XuGap
