import WardDag.Model
import GoT.Stmt.LabelAlgebra
/-! The relations of the current multiplet on labels, in the normalization of `Model`. From review E. -/
open GoT Matrix Complex
open GoT.Theory
noncomputable section
namespace GoT.WardLib.ModelLabels
variable {T : Theory}
/- Upstream's label operators: `q = descentPhase * √(2/a)`, so `q² a = 2i`. `HQ`/`Hb` are what `hQ`, `hbar`
with the clauses `Q`, `bar`, `smear` and `variation` give. -/
def UQ (T : Theory) (q : ℂ) (i : Fin 2) : Module.End ℂ T.L := q • ∑ j, eps i j • T.δb j
def Ub (T : Theory) (q : ℂ) (i : Fin 2) : Module.End ℂ T.L := (-q) • ∑ j, eps i j • T.δ j
def UJ (T : Theory) (c : ℂ) (i j : Fin 2) : T.L := c • ∑ β', ∑ β, (eps i β' * eps j β) • T.bi T.R β β'
def Ud (T : Theory) (i j : Fin 2) : Module.End ℂ T.L :=
  ∑ β', ∑ β, (eps i β' * eps j β) • ∑ μ, (-I * tm μ β β') • T.der μ

theorem bars (q : ℂ) (V : T.L) : Ub T q 1 V = q • T.δ 0 V ∧ Ub T q 0 V = -q • T.δ 1 V := by
  constructor <;> simp [Ub, eps, Fin.sum_univ_two]

theorem traceJ (h : Core T) (i : Fin 2) : T.bi (fun μ => T.J μ 0) 1 i =
    T.bi (fun μ => T.J μ 1) 0 i + (2 * T.r) • T.lamb i := by
  have := h.J_trace 0 1 i
  simp only [eps] at this
  norm_num at this
  rw [← this]; module

/-- `FZ.constraint`, with `cX = -(2/3) r c`. -/
theorem constraint (h : Core T) (q c : ℂ) (i : Fin 2) :
    Ub T q 1 (UJ T c i 0) - Ub T q 0 (UJ T c i 1) = (-(2 / 3) * T.r * c) • UQ T q i T.φb := by
  have e (α β β') : T.δ α (T.bi T.R β β') = _ := h.δR α β β'
  have t := traceJ h
  rw [(bars q _).1, (bars q _).2]
  have l (j) : T.δb j T.φb = T.lamb j := rfl
  fin_cases i <;> simp [UJ, UQ, eps, Fin.sum_univ_two, e, t, l] <;> module

/-- `FZ.chiral`. -/
theorem chiral (h : Core T) (q : ℂ) (i : Fin 2) : Ub T q i T.φb = 0 := by
  simp [Ub, (h.chiral _).2]

/-- `PointMultiplet.mixed` with the derivative of `Dictionary`. -/
theorem derivative (LA : Stmt.LabelAlgebra) (h : Core T) (q : ℂ) (hq : q * q * T.a = 2 * I) (i j : Fin 2) (V : T.L) :
    Ub T q j (UQ T q i V) + UQ T q i (Ub T q j V) = (2 : ℂ) • Ud T i j V := by
  have k (α β) : T.δb β (T.δ α V) = (T.a : ℂ) • T.dd α β V - T.δ α (T.δb β V) := by
    rw [← (LA T h).2.2.2.2.2.1 α β V]; abel
  simp only [Ub, UQ, Ud, Fin.sum_univ_two, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, k,
    dd, LinearMap.sum_apply, Fin.sum_univ_four]
  have hq' : q ^ 2 * (T.a : ℂ) = 2 * I := by rw [← hq]; ring
  fin_cases i <;> fin_cases j <;> simp [eps, tm, pauli] <;> match_scalars <;> (try simp only [Complex.coe_algebraMap]) <;> ring_nf <;>
    first | linear_combination hq' | linear_combination -hq' | linear_combination (-I) * hq' + 2 * I_sq |
      linear_combination I * hq' - 2 * I_sq | linear_combination (-I) * hq' - 2 * I_sq | linear_combination I * hq' + 2 * I_sq | skip

/-- third clause of `Dictionary`; `k' = -(q a / 2)`. -/
theorem descent (h : Core T) (q c : ℂ) (hc : c ≠ 0) (i j : Fin 2) :
    (-1 / (2 * (-(2 / 3) * T.r * c))) • Ub T q 0 (UJ T c i j) =
      (-(q * T.a / 2)) • ∑ β', ∑ β, (eps i β' * eps j β) • T.bi T.abar β β' := by
  have r0 := h.r_ne
  have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
  have k : (-1 / (2 * (-(2 / 3) * T.r * c)) * -q * c : ℂ) = -(q * T.a / 2) * (3 / (2 * T.r * T.a)) := by
    field_simp; ring
  have e (β β') : T.bi T.abar β β' = (3 / (2 * T.r * T.a)) • T.δ 1 (T.bi T.R β β') := by
    simp only [abar, bi, map_sum, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [(bars q _).2, UJ, map_smul, smul_smul, smul_smul, k, MulAction.mul_smul]
  congr 1
  simp only [e, map_sum, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- `PointMultiplet.curl_eq`: the left side is a multiple of `curlOpp`, and `curlOpp = δ 0 B` is in `bar 1`. -/
theorem curlMatch (h : Core T) (q c : ℂ) :
    Ud T 1 0 (Ub T q 0 (UJ T c 0 0)) - Ud T 0 0 (Ub T q 0 (UJ T c 1 0)) = (-I * q * c) • T.curlOpp := by
  have e (α β β') : T.δ α (T.bi T.R β β') = _ := h.δR α β β'
  rw [(bars q _).2, (bars q _).2]
  simp only [UJ, map_smul, map_sum, e, Fin.sum_univ_two, curlOpp, Ud, dd, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply, Fin.sum_univ_four, map_add, map_sub]
  simp [eps, tm, pauli]
  match_scalars <;> ring_nf <;> (try simp only [I_sq]) <;> (try ring_nf)
end GoT.WardLib.ModelLabels
