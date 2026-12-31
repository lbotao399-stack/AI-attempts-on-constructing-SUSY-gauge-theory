import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
namespace OriginalQuarter
open Matrix Filter
open scoped BigOperators Topology
noncomputable section

/-- An exact finite-order element near identity is identity once its finite
geometric sum is invertible. This uses no normality or eigenbasis. -/
theorem finiteOrder_eq_one_of_geom_unit {R : Type*} [Ring R]
    (T : R) (m : ℕ) (hp : T^m=1) (hu : IsUnit (∑j∈Finset.range m,T^j)) : T=1 := by
  have h := mul_geom_sum T m
  rw [hp,sub_self] at h
  obtain ⟨u,hu⟩ := hu
  rw [←hu] at h
  have hz : (T-1)*((u:R)*(↑u⁻¹:R))=0 := by rw [←mul_assoc,h,zero_mul]
  rw [Units.mul_inv, mul_one] at hz
  exact sub_eq_zero.mp hz

/-- In finite coordinate space the finite-order operator cannot approach
identity without eventually being identity. The determinant of its finite
geometric sum tends to the nonzero determinant of m times I. -/
theorem eventually_eq_one_of_finiteOrder_limit {n ι : Type*} [Fintype n] [DecidableEq n]
    {fl : Filter ι} (T : ι→Matrix n n ℂ) {m : ℕ} (hm : 0<m)
    (hp : ∀ i,T i^m=1) (hl : Tendsto T fl (𝓝 1)) : ∀ᶠ i in fl,T i=1 := by
  have hs : Tendsto (fun i=>∑j∈Finset.range m,T i^j) fl
      (𝓝 (∑j∈Finset.range m,(1:Matrix n n ℂ)^j)) :=
    tendsto_finsetSum _ (fun j _ => hl.pow j)
  have hsum : (∑j∈Finset.range m,(1:Matrix n n ℂ)^j)=(m:ℂ) • (1:Matrix n n ℂ) := by
    ext i j
    by_cases h : i=j
    · subst j; simp [Matrix.sum_apply,Matrix.smul_apply,nsmul_eq_mul]
    · simp [Matrix.sum_apply,Matrix.smul_apply,h]
  rw [hsum] at hs
  have hc : Continuous (fun A : Matrix n n ℂ=>A.det) := by
    simp_rw [Matrix.det_apply']
    fun_prop
  have hd := hc.continuousAt.tendsto.comp hs
  have hnz : det ((m:ℂ) • (1:Matrix n n ℂ))≠0 := by
    rw [det_smul,det_one,mul_one]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne')
  filter_upwards [hd.eventually_ne hnz] with i hi
  exact finiteOrder_eq_one_of_geom_unit (T i) m (hp i)
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hi))

/-- A constant matrix similar to the finite-order matrices tending to I is I. -/
theorem finiteOrder_similarity_limit {n ι : Type*} [Fintype n] [DecidableEq n]
    {fl : Filter ι} [fl.NeBot] (A : Matrix n n ℂ) (T : ι→Matrix n n ℂ)
    (P : ι→(Matrix n n ℂ)ˣ) (hT : ∀ i,T i=(↑(P i)⁻¹:Matrix n n ℂ)*A*(↑(P i):Matrix n n ℂ))
    {m : ℕ} (hm : 0<m) (hp : ∀ i,T i^m=1) (hl : Tendsto T fl (𝓝 1)) : A=1 := by
  obtain ⟨i,hi⟩ := (eventually_eq_one_of_finiteOrder_limit T hm hp hl).exists
  have hh : (↑(P i):Matrix n n ℂ)*T i*(↑(P i)⁻¹:Matrix n n ℂ)=A := by
    rw [hT]
    calc
      _ = ((↑(P i):Matrix n n ℂ)*(↑(P i)⁻¹:Matrix n n ℂ))*A*
          ((↑(P i):Matrix n n ℂ)*(↑(P i)⁻¹:Matrix n n ℂ)) := by noncomm_ring
      _ = _ := by rw [Units.mul_inv,one_mul,mul_one]
  rw [hi,mul_one,Units.mul_inv] at hh
  exact hh.symm

#print axioms finiteOrder_eq_one_of_geom_unit
#print axioms eventually_eq_one_of_finiteOrder_limit
#print axioms finiteOrder_similarity_limit
end
end OriginalQuarter
