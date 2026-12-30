import GoT.Proof.ChargeBound
import GoT.Lib.Deriv
import GoT.Lib.Move
import GoT.Lib.Labels
import XuGap.Superalgebra

/-!
# The charges of `SYM` as upstream's superalgebra

`XuGap` uses the lower momentum: `U(x) = exp i (t P₀ + x·P)`. `SYM` uses the upper one:
`U(x) = exp i (t H - x·P)`. The unitaries `U(x)` are the same, so `P_k` changes sign. Then
`{Q, Q*} = a (H + P·σ)` becomes `a (P₀ - P·σ)`, and `Superalgebra.mixed` asks for the sign `+`.
So the `Q` of `XuGap` is the dotted charge of `SYM`, with its index lowered by `ε` and with the
factor `√(2/a)`. The field `h ↦ φ_V(h)` keeps its test function in all eight rows.
-/

noncomputable section
open Complex
open scoped InnerProductSpace SchwartzMap

namespace GoT.WardLib.ModelAlgebra

variable {T : Theory}

theorem nsmul' (c : ℂ) (A : Module.End ℂ T.U.smooth) : (-c) • A = -(c • A) :=
  LinearMap.ext fun v => _root_.neg_smul c (A v)
theorem nmul (A B : Module.End ℂ T.U.smooth) : (-A) * B = -(A * B) := LinearMap.ext fun _ => rfl
theorem muln (A B : Module.End ℂ T.U.smooth) : A * (-B) = -(A * B) :=
  LinearMap.ext fun v => map_neg A (B v)
theorem smuln (c : ℂ) (A : Module.End ℂ T.U.smooth) : c • (-A) = -(c • A) :=
  LinearMap.ext fun v => _root_.smul_neg c (A v)
theorem nneg (A : Module.End ℂ T.U.smooth) : -(-A) = A := LinearMap.ext fun v => _root_.neg_neg (A v)
theorem one' (A : Module.End ℂ T.U.smooth) : (-1 : ℂ) • A = -A := by rw [nsmul', one_smul]

/-- The lower momentum. -/
def low (T : Theory) (ν : Fin 4) : Module.End ℂ T.U.smooth :=
  if ν = 0 then T.U.P 0 else -T.U.P ν

/-- `P_ν = -i d/dr U(r e_ν)` for all four `ν`, as in `ContinuumSector.momentum`. -/
theorem low_gen (ν : Fin 4) : low T ν = (-I) • T.U.gen (EuclideanSpace.single ν 1) := by
  unfold low PoincareRep.P
  by_cases h : ν = 0
  · rw [if_pos h, if_pos rfl, h]
  · rw [if_neg h, if_neg h, nsmul']

theorem low_deriv (ν : Fin 4) (v : T.U.smooth) :
    HasDerivAt (fun r : ℝ => T.U.trans (r • EuclideanSpace.single ν 1) (v : T.H))
      (I • (low T ν v : T.H)) 0 := by
  have e : I • (low T ν v : T.H) = (T.U.gen (EuclideanSpace.single ν 1) v : T.H) := by
    rw [low_gen]
    simp [smul_smul]
  rw [e]
  exact Deriv.orbit_deriv v _

theorem gen_comm (A B : Module.End ℂ T.U.smooth)
    (adj : ∀ v w : T.U.smooth, ⟪(w : T.H), (A v : T.H)⟫_ℂ = -⟪(B w : T.H), (v : T.H)⟫_ℂ)
    (mv : ∀ x v, A (T.U.move x v) = T.U.move x (A v)) (e : E4) : Commute (T.U.gen e) A := by
  refine LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
  have a := (hasDerivAt_const (0 : ℝ) (w : T.H)).inner ℂ (Deriv.orbit_deriv (A v) e)
  have b := ((hasDerivAt_const (0 : ℝ) (B w : T.H)).inner ℂ (Deriv.orbit_deriv v e)).neg
  have k : (fun r : ℝ => ⟪(w : T.H), T.U.trans (r • e) (A v : T.H)⟫_ℂ) =
      -fun r : ℝ => ⟪(B w : T.H), T.U.trans (r • e) (v : T.H)⟫_ℂ := by
    funext r
    have m : T.U.trans (r • e) (A v : T.H) = (A (T.U.move (r • e) v) : T.H) := by rw [mv]; rfl
    rw [m, adj]
    rfl
  rw [k] at a
  have u := a.unique b
  simp only [inner_zero_left, add_zero] at u
  rw [Module.End.mul_apply, Module.End.mul_apply, adj]
  exact u

/-- `√(2/a)`. -/
def nrm (T : Theory) : ℝ := √(2 / T.a)

theorem nrm_sq (S : Core T) : nrm T * nrm T * T.a = 2 := by
  have := S.a_pos
  rw [nrm, Real.mul_self_sqrt (by positivity)]
  field_simp

/-- The charges of `XuGap`: `Q_i = √(2/a) ε_{ij} Q̄_j`, `bar_i = -√(2/a) ε_{ij} Q_j`. -/
def chQ (T : Theory) (i : Fin 2) : Module.End ℂ T.U.smooth :=
  (nrm T : ℂ) • ∑ j, eps i j • T.Qb j
def chB (T : Theory) (i : Fin 2) : Module.End ℂ T.U.smooth :=
  (-(nrm T : ℂ)) • ∑ j, eps i j • T.Q j

/-- With the undotted charge and no `ε` the algebra has the **upper** momentum. So this choice
does not satisfy `Superalgebra.mixed` for the momentum that generates `U` in `XuGap`. -/
theorem naive_mixed (S : Core T) (i j : Fin 2) :
    ((nrm T : ℂ) • T.Q i) * (-(nrm T : ℂ) • T.Qb j) + (-(nrm T : ℂ) • T.Qb j) * ((nrm T : ℂ) • T.Q i)
      = (2 : ℂ) • XuGap.bispinor T.U.P i j := by
  have n : (nrm T : ℂ) * nrm T * T.a = 2 := by exact_mod_cast nrm_sq S
  have m := S.charge_mixed i j
  have e : ((nrm T : ℂ) • T.Q i) * (-(nrm T : ℂ) • T.Qb j) +
      (-(nrm T : ℂ) • T.Qb j) * ((nrm T : ℂ) • T.Q i) =
      (-((nrm T : ℂ) * nrm T)) • (T.Q i * T.Qb j + T.Qb j * T.Q i) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    congr 2 <;> ring
  rw [e, m, smul_smul, neg_mul_neg, n]
  congr 1
  fin_cases i <;> fin_cases j <;>
    simp [XuGap.bispinor, pauli, Fin.sum_univ_four, sub_eq_add_neg, nsmul', one']

theorem chQ0 : chQ T 0 = (nrm T : ℂ) • T.Qb 1 := by
  rw [chQ, Fin.sum_univ_two, show eps 0 0 = 0 from rfl, show eps 0 1 = 1 by simp [eps], zero_smul,
    zero_add, one_smul]
theorem chQ1 : chQ T 1 = (-(nrm T : ℂ)) • T.Qb 0 := by
  rw [chQ, Fin.sum_univ_two, show eps 1 0 = -1 by simp [eps], show eps 1 1 = 0 by simp [eps],
    zero_smul, add_zero, one', smuln, nsmul']
theorem chB0 : chB T 0 = (-(nrm T : ℂ)) • T.Q 1 := by
  rw [chB, Fin.sum_univ_two, show eps 0 0 = 0 from rfl, show eps 0 1 = 1 by simp [eps], zero_smul,
    zero_add, one_smul]
theorem chB1 : chB T 1 = (nrm T : ℂ) • T.Q 0 := by
  rw [chB, Fin.sum_univ_two, show eps 1 0 = -1 by simp [eps], show eps 1 1 = 0 by simp [eps],
    zero_smul, add_zero, one', smuln, nsmul', nneg]

theorem scale (x y : ℂ) (A B : Module.End ℂ T.U.smooth) :
    (x • A) * (y • B) + (y • B) * (x • A) = (x * y) • (A * B + B * A) := by
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, mul_comm y x]

theorem P_Q (S : Core T) (ν α) : Commute (low T ν) (T.Q α) := by
  rw [low_gen]
  exact (gen_comm _ _ (Move.star_charge S α) (ChargeBound.charge_move S α) _).smul_left _
theorem P_Qb (S : Core T) (ν α) : Commute (low T ν) (T.Qb α) := by
  rw [low_gen]
  exact (gen_comm _ _ (S.charge_star α) (ChargeBound.chargeb_move S α) _).smul_left _

/-- `SYM` gives the superalgebra of `XuGap` on its smooth vectors, with the lower momentum. -/
def algebra (S : Core T) (hd : Dense (T.U.smooth : Set T.H)) : XuGap.Superalgebra T.U.smooth where
  dense := hd
  P := low T
  Q := chQ T
  bar := chB T
  adj i x y := by
    have s (j) : ⟪(T.Qb j x : T.H), (y : T.H)⟫_ℂ = -⟪(x : T.H), (T.Q j y : T.H)⟫_ℂ := by
      rw [Move.star_charge S, neg_neg]
    change ⟪(chQ T i x : T.H), (y : T.H)⟫_ℂ = ⟪(x : T.H), (chB T i y : T.H)⟫_ℂ
    match i with
    | 0 =>
      rw [chQ0, chB0, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul,
        Submodule.coe_smul, inner_smul_left, inner_smul_right, s, conj_ofReal]; ring
    | 1 =>
      rw [chQ1, chB1, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul,
        Submodule.coe_smul, inner_smul_left, inner_smul_right, s, map_neg, conj_ofReal]; ring
  mixed i j := by
    have n : (nrm T : ℂ) * nrm T * T.a = 2 := by exact_mod_cast nrm_sq S
    have m (k l) : T.Qb k * T.Q l + T.Q l * T.Qb k =
        -(T.a : ℂ) • ∑ μ, pauli μ l k • T.U.P μ := by rw [add_comm, S.charge_mixed]
    fin_cases i <;> fin_cases j
    · change chQ T 0 * chB T 0 + chB T 0 * chQ T 0 = _
      rw [chQ0, chB0, scale, m, smul_smul,
        show (nrm T : ℂ) * -(nrm T : ℂ) * -(T.a : ℂ) = 2 by rw [← n]; ring]
      simp [XuGap.bispinor, low, pauli, Fin.sum_univ_four, nsmul', one', smuln, nneg, sub_eq_add_neg]
    · change chQ T 0 * chB T 1 + chB T 1 * chQ T 0 = _
      rw [chQ0, chB1, scale, m, smul_smul,
        show (nrm T : ℂ) * (nrm T : ℂ) * -(T.a : ℂ) = -2 by rw [← n]; ring]
      simp [XuGap.bispinor, low, pauli, Fin.sum_univ_four, nsmul', one', smuln, nneg, sub_eq_add_neg]
      try module
    · change chQ T 1 * chB T 0 + chB T 0 * chQ T 1 = _
      rw [chQ1, chB0, scale, m, smul_smul,
        show -(nrm T : ℂ) * -(nrm T : ℂ) * -(T.a : ℂ) = -2 by rw [← n]; ring]
      simp [XuGap.bispinor, low, pauli, Fin.sum_univ_four, nsmul', one', smuln, nneg, sub_eq_add_neg]
      try module
    · change chQ T 1 * chB T 1 + chB T 1 * chQ T 1 = _
      rw [chQ1, chB1, scale, m, smul_smul,
        show -(nrm T : ℂ) * (nrm T : ℂ) * -(T.a : ℂ) = 2 by rw [← n]; ring]
      simp [XuGap.bispinor, low, pauli, Fin.sum_univ_four, nsmul', one', smuln, nneg, sub_eq_add_neg]
  qq i j := by
    have z (α β) : T.Qb α * T.Qb β + T.Qb β * T.Qb α = 0 := Qb_anti S α β
    match i, j with
    | 0, 0 => rw [chQ0, scale, z, smul_zero]
    | 0, 1 => rw [chQ0, chQ1, scale, z, smul_zero]
    | 1, 0 => rw [chQ0, chQ1, scale, z, smul_zero]
    | 1, 1 => rw [chQ1, scale, z, smul_zero]
  bb i j := by
    match i, j with
    | 0, 0 => rw [chB0, scale, S.charge_anti, smul_zero]
    | 0, 1 => rw [chB0, chB1, scale, S.charge_anti, smul_zero]
    | 1, 0 => rw [chB0, chB1, scale, S.charge_anti, smul_zero]
    | 1, 1 => rw [chB1, scale, S.charge_anti, smul_zero]
  commQ μ i := by
    match i with
    | 0 => rw [chQ0]; exact (P_Qb S μ 1).smul_right _
    | 1 => rw [chQ1]; exact (P_Qb S μ 0).smul_right _
  commBar μ i := by
    match i with
    | 0 => rw [chB0]; exact (P_Q S μ 1).smul_right _
    | 1 => rw [chB1]; exact (P_Q S μ 0).smul_right _

end GoT.WardLib.ModelAlgebra
