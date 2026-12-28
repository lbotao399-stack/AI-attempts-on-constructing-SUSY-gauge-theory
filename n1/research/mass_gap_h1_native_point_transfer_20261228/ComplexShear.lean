import D4Bridge.CartesianShear

/-! A complex additive representation with a common doubling conjugacy has polynomial field readings. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {E : Type} [NormedRing E]

theorem complex_shear [NormedAlgebra ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E] (f : ℂ → E) (hc : Continuous f) (hz : f 0 = 1)
    (hp : ∀ x y, f (x+y) = f x * f y) (s t : E) (a : s*t = 1) (b : t*s = 1)
    (e : ∀ z, s*f z*t = f (z+z)) (L : E →ₗ[ℂ] V) :
    (fun z => L (f z)) ∈ shearSeries V := by
  obtain ⟨n,P,u⟩ := orbit_polynomial (f := fun x : ℝ => f x)
    (hc.comp Complex.continuous_ofReal) (by simpa using hz)
    (by intros; simp only [Complex.ofReal_add,hp]) s t a b
    (fun x => by simpa only [Complex.ofReal_add] using e x)
  obtain ⟨m,Q,v⟩ := orbit_polynomial (f := fun x : ℝ => f (x*Complex.I))
    (hc.comp (Complex.continuous_ofReal.mul continuous_const)) (by simpa using hz)
    (by intros; simp only [Complex.ofReal_add,add_mul,hp]) s t a b
    (fun x => by simpa only [Complex.ofReal_add,add_mul] using e (x*Complex.I))
  have cast (x : ℝ) (y : E) : x • y = (x:ℂ) • y := RCLike.real_smul_eq_coe_smul (K := ℂ) x y
  convert cartesian_sum (fun i j => L (P i * Q j)) using 1
  funext z
  have eq : f z = f z.re * f (z.im*Complex.I) := by rw [← hp,Complex.re_add_im]
  rw [eq,u,v,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,cast,cast,map_smul,map_smul,
    Complex.ofReal_pow,Complex.ofReal_pow]

#print axioms XuGap.NativeSchwartz.complex_shear
end XuGap.NativeSchwartz
