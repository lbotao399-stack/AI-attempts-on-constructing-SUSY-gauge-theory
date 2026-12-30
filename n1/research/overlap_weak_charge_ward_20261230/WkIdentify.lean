import WkDrop
import WkExact

/-!
# One sequence fixes the action for all admissible test functions
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

open LocalStress

theorem identify (s : Seed T) (c : VacuumBalance.Core T) (d : OddLocal.Cyclic T)
    {J : Fin 4 → T.L} {Q : Module.End ℂ T.U.smooth}
    (k : ∑ μ, T.der μ (J μ) = 0) (l : Local T J) (j : Channel T (J 0) Q)
    {ρ : ℝ} {g h : Test} {η : ℝ → ℂ} (a : Plateau ρ g η)
    (u : ContDiff ℝ ∞ η) (b : HasCompactSupport η) (m : (∫ t, η t) = 1)
    (ch : HasCompactSupport h) (z : InDiamond ρ h) (V Y : T.L)
    (r : Q * T.field V h - T.field (T.par V) h * Q = T.field Y h) :
    act T V h (T.field (J 0) g) = T.field Y h := by
  obtain ⟨R,f,θ,t,p,q⟩ := j
  refine exact_action c d ch q ?_ r
  filter_upwards [t.eventually (eventually_ge_atTop ρ)] with n hn
  obtain ⟨_,i,v,w,e⟩ := p n
  have h' : Plateau ρ (f n) (θ n) := fun x hx => e x (by linarith)
  exact independent s k l z h' a i v w u b m V

#print axioms WeakWard.identify
end WeakWard
