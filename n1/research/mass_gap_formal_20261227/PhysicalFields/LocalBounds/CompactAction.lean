import LocalBounds.ComplexColumn
import LocalBounds.SpinCartan
/-! Local samples on the compact angle suffice. Only an accumulating
family of nonzero angles is used. No covariance of the separated
readings at noncompact parameters is needed. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {A : SL2 →* (V ≃ₗ[ℂ] V)}
    {poly : tensorOrbits A} {X : firstForm V}

theorem Compose.angle_accumulation {f g : ℂ → V} (a : entireFields f) (b : entireFields g)
    (p : ∃ᶠ t in 𝓝[≠] (0 : ℝ), f (imagAngle t) = g (imagAngle t)) (u : ℂ) :
    f u = g u := by
  have t : Tendsto imagAngle (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [imagAngle,Complex.ofReal_zero,mul_zero] using
        ((continuous_const.mul Complex.continuous_ofReal).tendsto
          (0:ℝ) : Tendsto (fun t : ℝ => Complex.I*t) (𝓝 0) _).mono_left
            (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hθ)
  apply separate_linear
  intro l
  have d : AnalyticOnNhd ℂ (fun r => l (f r)) univ := fun r _ => (a l).analyticAt r
  have e : AnalyticOnNhd ℂ (fun r => l (g r)) univ := fun r _ => (b l).analyticAt r
  exact congrFun (d.eq_of_frequently_eq e (t.frequently (p.mono fun _ h => congrArg l h))) u

theorem Compose.undotted_product (g h : SL2) (x : Z) :
    spinorProduct (↑(g*h) : Mat2) x =
      spinorProduct (g : Mat2) (spinorProduct (h : Mat2) x) := by
  apply Prod.ext <;> simp [spinorProduct,Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply,Fin.sum_univ_two] <;> ring

def Compose.firstAt (A : SL2 →* (V ≃ₗ[ℂ] V)) (X : firstForm V) (g : SL2) : Prop :=
  ∀ x y z, A g (X x y z) =
    X (spinorProduct (g : Mat2) x) (dottedImage g y) (dottedImage g z)

theorem Compose.first_product {g h : SL2} (u : firstAt A X g) (v : firstAt A X h) :
    firstAt A X (g*h) := by
  intro x y z
  rw [map_mul,LinearEquiv.mul_apply,v,u,undotted_product,dotted_product,dotted_product]

theorem Compose.compact_first (rot : ∀ k : SU2, firstAt A X k.val)
    (angle : ∃ᶠ t in 𝓝[≠] (0 : ℝ), ∀ x y z,
      complexLab poly north_direction (imagAngle t) (X x y z) =
        X (complexColumn (imagAngle t) x) (complexColumn (imagAngle t) y)
          (complexColumn (imagAngle t) z)) : firstTensor A X := by
  intro g
  obtain ⟨k,l,t,rfl⟩ := spin_cartan g
  refine first_product (first_product (rot k) ?_) (rot l)
  intro x y z
  have p := angle_accumulation (complex_lab_entire poly north_direction (X x y z))
    (entire_first X x y z) (angle.mono fun _ h => h x y z) t
  rw [complex_lab_real,north_diagonal,(complex_column_real t x).1,
    (complex_column_real t y).2,(complex_column_real t z).2] at p
  exact p

theorem Compose.compact_invariant {x : V} (rot : ∀ k : SU2, A k.val x = x)
    (angle : ∃ᶠ t in 𝓝[≠] (0 : ℝ), complexLab poly north_direction (imagAngle t) x = x) :
    ∀ g, A g x = x := by
  intro g
  obtain ⟨k,l,t,rfl⟩ := spin_cartan g
  have p := angle_accumulation (complex_lab_entire poly north_direction x) (entire_const x) angle t
  rw [complex_lab_real,north_diagonal] at p
  rw [map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,rot,p,rot]

#print axioms XuGap.Compose.angle_accumulation
#print axioms XuGap.Compose.undotted_product
#print axioms XuGap.Compose.first_product
#print axioms XuGap.Compose.compact_first
#print axioms XuGap.Compose.compact_invariant
end XuGap
