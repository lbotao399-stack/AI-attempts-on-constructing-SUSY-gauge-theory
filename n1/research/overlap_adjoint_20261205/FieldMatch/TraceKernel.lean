import LocalBounds.PhysicalHook

/-!
# A symmetric stress determined only up to its metric component
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem alternate_two (B : D1.S → D1.S → V)
    (skew : ∀ i j, B i j = -B j i) (i j : D1.S) :
    B i j = D1.eps i j • B 0 1 := by
  have d (k : D1.S) : B k k = 0 := by
    have a : (2:ℂ) • B k k = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp (skew k k)
    exact (smul_eq_zero.mp a).resolve_left two_ne_zero
  fin_cases i <;> fin_cases j <;> simp [D1.eps,d]
  exact skew 1 0

theorem zero_dotted (K : D1.Vec → D1.Vec → V)
    (hz : ∀ z a b, D1.Tz K z a b = 0) (a b i j : D1.S) :
    K (a,i) (b,j) = D1.eps i j • K (a,0) (b,1) := by
  have u := hz D1.north a b
  have v := hz D1.south a b
  have w := hz D1.plus a b
  simp only [D1.north,D1.south,D1.plus,D1.Tz,D1.mix,one_smul,zero_smul,
    add_zero,zero_add] at u v w
  rw [u,v,zero_add,add_zero,add_comm] at w
  fin_cases i <;> fin_cases j <;> simp [D1.eps,u,v]
  exact eq_neg_iff_add_eq_zero.mpr w

theorem metric_kernel (K : D1.Vec → D1.Vec → V)
    (symm : ∀ u v, K u v = K v u) (hz : ∀ z a b, D1.Tz K z a b = 0)
    (u v : D1.Vec) : K u v = D1.g u v • K (0,0) (1,1) := by
  have h (a b : D1.S) : K (a,0) (b,1) = -K (b,0) (a,1) := by
    rw [symm (a,0),zero_dotted K hz b a 1 0]
    simp [D1.eps]
  obtain ⟨a,i⟩ := u
  obtain ⟨b,j⟩ := v
  rw [zero_dotted K hz,alternate_two (fun x y => K (x,0) (y,1)) h a b,
    smul_smul,mul_comm]
  rfl

variable {H τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D} {M : PointMultiplet S V τ}
    {κ : ℝ} {T : D1.Vec → D1.Vec → V}

theorem physical_trace (hk : κ ≠ 0) (symm : ∀ u v, T u v = T v u) (law : D1.Stress M T κ) :
    ∃ χ : V, T = D1.fzTensor M κ χ := by
  let K := fun u v => T u v - D1.fzTensor M κ 0 u v
  have h (u v) : K u v = K v u := by
    unfold K
    rw [symm u v,D1.fz_symmetric M κ 0 u v]
  have dn : (2 * Complex.I * κ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by exact_mod_cast hk)
  have k (z a b) : D1.Tz K z a b = 0 := by
    have e := (law z a b).symm.trans (D1.fz_stress M hk (0:V) z a b)
    have m := (smul_right_injective V dn) (add_right_cancel (add_right_cancel e))
    have l : D1.Tz K z a b = D1.Tz T z a b - D1.Tz (D1.fzTensor M κ 0) z a b := by
      unfold D1.Tz D1.mix K
      module
    rw [l,m,sub_self]
  refine ⟨K (0,0) (1,1),?_⟩
  funext u v
  have e := metric_kernel K h k u v
  change T u v - D1.fzTensor M κ 0 u v = _ at e
  rw [sub_eq_iff_eq_add] at e
  rw [e,add_comm]
  simp only [D1.fzTensor,smul_zero,add_zero]

theorem trace_kernel (hk : κ ≠ 0) (symm : ∀ u v, T u v = T v u)
    (law : D1.Stress M T κ) (o : Bool) :
    D1.project (D1.raw M o κ T) = D1.project (D1.raw M o κ (D1.fzTensor M κ 0)) := by
  obtain ⟨χ,rfl⟩ := physical_trace hk symm law
  exact D1.trace_independent M o κ χ

#print axioms XuGap.EnergyUnits.trace_kernel
#print axioms XuGap.EnergyUnits.alternate_two
#print axioms XuGap.EnergyUnits.zero_dotted
#print axioms XuGap.EnergyUnits.metric_kernel
#print axioms XuGap.EnergyUnits.physical_trace
end EnergyUnits
end XuGap
