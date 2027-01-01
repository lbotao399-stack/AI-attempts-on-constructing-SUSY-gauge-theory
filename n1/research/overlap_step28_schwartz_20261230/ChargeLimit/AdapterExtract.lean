import ChargeLimit.AdapterSource
import ChargeLimit.BornSlash

/-! A real vector of gauge coefficients can be recovered from any one spin row before integration. -/
noncomputable section
open Paper Matrix
open scoped Topology
namespace ChargeLimit.Adapter
open Equation (Edge Mark flow spot turn score coarse)
variable {N : ℕ+} {x : Lattice N} {i : Fin 4} {a : Fin 3}
  {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

def row (x : Lattice N) (α : Fin 4) (g : Fin 4 → Fin 3 → ℝ) : Grassmann N :=
  ∑ i, ∑ a, (g i a : ℂ) • turnField x α i a

def lane (g : Fin 4 → Fin 3 → ℝ) (a : Fin 3) : Paper.Space := WithLp.toLp 2 (fun i => g i a)

lemma entry (p q : Component N) :
    Paper.deriv p (gluino q) = if p = q then 1 else 0 := by
  have h := deriv_gen p q (1 : Grassmann N)
  rw [one_mul,Paper.deriv_one,zero_mul,sub_zero] at h
  exact h

lemma extract (x : Lattice N) (α s : Fin 4) (g : Fin 4 → Fin 3 → ℝ) (a : Fin 3) :
    Paper.deriv (x,s,a) (row x α g) = Born.slash (lane g a) α s • (1 : Grassmann N) := by
  simp only [row,turnField,map_sum,map_smul,entry,Prod.mk.injEq,true_and,smul_ite,
    smul_zero,ite_and,Born.slash,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_smul,
    mul_smul]
  simp [Born.coord,lane]

theorem detected (x : Lattice N) (α : Fin 4) (g : Fin 4 → Fin 3 → ℝ)
    {i : Fin 4} {a : Fin 3} (h : g i a ≠ 0) : row x α g ≠ 0 := by
  intro he
  have hz (s : Fin 4) : Born.slash (lane g a) α s = 0 := by
    have hk := extract x α s g a
    rw [he,map_zero,eq_comm,smul_eq_zero] at hk
    exact hk.resolve_right one_ne_zero
  have hh := congrArg (fun M : Cube.Mat => M α α) (Born.slash_square (lane g a))
  have hn : lane g a ≠ 0 := fun eq => h (congrArg (fun v : Paper.Space => v i) eq)
  apply Born.radius_ne hn
  simpa [Matrix.mul_apply,hz,eq_comm] using hh

end ChargeLimit.Adapter
