import D4Bridge.PairTransform

/-! Use right translation of vector-valued functions. Evaluation at the identity separates the orbit map. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}


variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {m n : ℕ} {A : Λ →* Module.End ℂ V}
def pairHull (B : SpinKinematics Z.action) (A : Λ →* Module.End ℂ V) :
    Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ (m n : ℕ) (E : BiSpin m n →ₗ[ℂ] V), pairLaw B A E ∧
    x ∈ LinearMap.range E}

theorem pair_subset {E : BiSpin m n →ₗ[ℂ] V} (h : pairLaw B A E) :
    LinearMap.range E ≤ pairHull B A :=
  fun _ hx => Submodule.subset_span ⟨m,n,E,h,hx⟩

def rightSpin (Λ V : Type) [Group Λ] [AddCommGroup V] [Module ℂ V] :
    Λ →* Module.End ℂ (Λ → V) where
  toFun g :=
    { toFun := fun f h => f (h*g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f h; change f (h*1) = f h; rw [mul_one]
  map_mul' g k := by ext f h; change f (h*(g*k)) = f ((h*g)*k); rw [mul_assoc]

def spinOrbitMap (A : Λ →* Module.End ℂ V) : V →ₗ[ℂ] (Λ → V) where
  toFun v g := A g v
  map_add' := by intro x y; funext g; exact map_add _ _ _
  map_smul' := by intro c v; funext g; exact map_smul _ _ _

omit [TopologicalSpace Λ] [MeasurableSpace Λ] in
theorem spin_orbit_injective (A : Λ →* Module.End ℂ V) : Function.Injective (spinOrbitMap A) := by
  intro u v he
  have e : A 1 u = A 1 v := congrFun he 1
  simpa using e

omit [TopologicalSpace Λ] [MeasurableSpace Λ] in
theorem spin_orbit_action (A : Λ →* Module.End ℂ V) (g : Λ) (v : V) :
    rightSpin Λ V g (spinOrbitMap A v) = spinOrbitMap A (A g v) := by
  funext h
  change A (h*g) v = A h (A g v)
  rw [map_mul, Module.End.mul_apply]

def pairCoefficient (B : SpinKinematics Z.action) (v : V)
    (i : Fin (m+1) × Fin (n+1)) : BiSpin m n →ₗ[ℂ] (Λ → V) where
  toFun x g := pairTransform m n (B.matrix g) x i • v
  map_add' := by intro x y; funext g; simp [add_smul]
  map_smul' := by intro c x; funext g; simp [smul_smul]

theorem pair_coefficient (B : SpinKinematics Z.action) (v : V)
    (i : Fin (m+1) × Fin (n+1)) : pairLaw B (rightSpin Λ V) (pairCoefficient B v i) := by
  intro g u d
  funext h
  change pairTransform m n (B.matrix (h*g)) (spinPairPower m n u d) i • v =
    pairTransform m n (B.matrix h)
      (spinPairPower m n (B.matrix g u) (dottedMap (B.matrix g) d)) i • v
  rw [map_mul,pair_transform_mul,Module.End.mul_apply,pair_transform m n (B.matrix g)]

#print axioms XuGap.NativeSchwartz.pairHull
#print axioms XuGap.NativeSchwartz.pair_subset
#print axioms XuGap.NativeSchwartz.rightSpin
#print axioms XuGap.NativeSchwartz.spinOrbitMap
#print axioms XuGap.NativeSchwartz.spin_orbit_injective
#print axioms XuGap.NativeSchwartz.spin_orbit_action
#print axioms XuGap.NativeSchwartz.pairCoefficient
#print axioms XuGap.NativeSchwartz.pair_coefficient
end XuGap.NativeSchwartz
