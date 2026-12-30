import SelectedSector.Periodic
import SelectedSector.Subsequence

/-! Recover a common scalar primitive from the very same A rotations
and moving test rows as the periodic comparison. The separated
reading uses the uncorrected coefficients at every radius. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} (P : Periodic A ξ ξP) (R : Extraction)

def Periodic.average (n : ℕ) := ∑ g, A.weight g • A.act g (P.d n)

def Periodic.observed (m : E →ₗ[ℂ] ℂ) (c : ℂ) (n : ℕ) :=
  ∑ g, A.weight g * (P.number g n * c + m (P.u g n))

omit [FiniteDimensional ℂ E] in
theorem Periodic.average_closed :
    Tendsto (fun n => q (P.average n)) atTop (𝓝 0) := by
  simp only [Periodic.average,map_sum,map_smul]
  simpa only [smul_zero,Finset.sum_const_zero] using tendsto_finset_sum Finset.univ
    (fun g _ => (P.closed g).const_smul (A.weight g))

def Periodic.coefficient := R.take P.average

omit [FiniteDimensional ℂ V] in
theorem Periodic.in_neutral : P.coefficient R ∈ neutral :=
  R.contained P.average fun n => A.averaged (P.d n)

theorem Periodic.exact : ∃ y, b y = P.coefficient R :=
  A.shell.scalar_exact _ (P.in_neutral R) (R.annihilate _ q P.average_closed)

def Periodic.primitive := (P.exact R).choose

theorem Periodic.chosen : b (P.primitive R) = P.coefficient R :=
  (P.exact R).choose_spec

omit [FiniteDimensional ℂ V] in
theorem Periodic.mean_error (m : E →ₗ[ℂ] ℂ) (c : ℂ) :
    Tendsto (fun n => P.observed m c n - (ξ*c + m (P.average n))) atTop (𝓝 0) := by
  have he (g : G) : Tendsto (fun n => A.weight g *
      ((P.number g n - ξ)*c + m (P.u g n - A.act g (P.d n)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,map_zero,zero_mul,add_zero,mul_zero] using
      (((P.regular g).mul_const c).add
        ((m.continuous_of_finiteDimensional.tendsto _).comp (P.rotate g))).const_mul (A.weight g)
  have h := tendsto_finset_sum Finset.univ (fun g _ => he g)
  rw [Finset.sum_const_zero] at h
  apply h.congr'
  filter_upwards with n
  simp only [Periodic.observed,Periodic.average,map_sum,map_smul,smul_eq_mul,map_sub]
  have e : ξ*c = ∑ g, A.weight g * (ξ*c) := by rw [←Finset.sum_mul,A.total,one_mul]
  rw [e,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g _
  ring

theorem Periodic.finite (m : E →ₗ[ℂ] ℂ) (c : ℂ) :
    R.eval (P.observed m c) - ξ*c = m (b (P.primitive R)) := by
  rw [P.chosen,Periodic.coefficient,←R.read]
  have a : R.eval (P.observed m c) = R.eval
      ((fun _ => ξ*c) + (fun n => m (P.average n))) := R.compare (P.mean_error m c)
  rw [a,map_add,R.ordinary tendsto_const_nhds,add_sub_cancel_left]

theorem Periodic.value {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    (m : E →ₗ[ℂ] ℂ) (c : ℂ) (f : ℝ → ℂ)
    (h : Tendsto (fun n => f (τ n) - P.observed m c n) atTop (𝓝 0)) :
    (R.part τ hτ).value f - ξ*c = m (b (P.primitive R)) := by
  change R.eval (fun n => f (τ n)) - ξ*c = _
  rw [R.compare (f:=fun n => f (τ n)) (g:=P.observed m c) h,P.finite]

#print axioms XuGap.SelectedSector.Periodic.average
#print axioms XuGap.SelectedSector.Periodic.observed
#print axioms XuGap.SelectedSector.Periodic.average_closed
#print axioms XuGap.SelectedSector.Periodic.coefficient
#print axioms XuGap.SelectedSector.Periodic.in_neutral
#print axioms XuGap.SelectedSector.Periodic.exact
#print axioms XuGap.SelectedSector.Periodic.primitive
#print axioms XuGap.SelectedSector.Periodic.chosen
#print axioms XuGap.SelectedSector.Periodic.mean_error
#print axioms XuGap.SelectedSector.Periodic.finite
#print axioms XuGap.SelectedSector.Periodic.value
end XuGap.SelectedSector
