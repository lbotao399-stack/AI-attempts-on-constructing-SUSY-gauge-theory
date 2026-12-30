import WardDag.Model
import WardDag.Dictionary
import WardLib.ModelCharges
import WardLib.ModelLorentz
import WardLib.ArcTurn
import GoT.Stmt.RotationCovariance
/-! The operators of upstream's angular sheet at the ray `u`, on our labels (T10): `nullD`, `rightHook.q`, `rightHook.p`,
`rayCurrent` and the boost at `u`, written with the turn `gg` from `u` to `e₀`. Upstream's axis of `e₀` is our third axis. -/
noncomputable section
open scoped ComplexConjugate InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT.WardLib.SheetRay
open GoT Ward WardProof
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

variable {T : Theory} {M : Model T}

/-- `k` is the constant of `q`, `k'` that of the current. -/
def k' (T : Theory) : ℂ := -(ModelCharges.qq T * T.a / 2)
theorem k_mul (hT : Core T) : ModelCharges.qq T * k' T = -I := by
  have := ModelCharges.qq_sq hT
  unfold k'; linear_combination (-1 / 2 : ℂ) * this

/-- the contraction of `δ R` with a spinor `z`; it is `abar` for `z = e₀` -/
def az (T : Theory) (z : XuGap.WeylPair) (μ : Fin 4) : T.L :=
  (3 / (2 * T.r * T.a) : ℂ) • (z 0 • T.δ 1 (T.R μ) - z 1 • T.δ 0 (T.R μ))
theorem az_unit : az T (XuGap.spinUnit 0) = T.abar := by
  funext μ; simp [az, Theory.abar, XuGap.spinUnit]

/-! ### The charge, the momenta and the current in any polarization -/
theorem q_lab (hT : Core T) (M : Model T) (d : XuGap.WeylPair) (V : T.L) (z : ℂ) : M.F.rightHook.q d (lab T V z) =
    lab T (ModelCharges.qq T • (d 1 • T.δ 0 V - d 0 • T.δ 1 V)) 0 := by
  change (d 0 • M.F.bar 0 + d 1 • M.F.bar 1) (lab T V z) = _
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, ModelCharges.bar_lab M hT, ModelCharges.bar_lab M hT,
    (ModelLabels.bars _ _).1, (ModelLabels.bars _ _).2, ModelCharges.lab_smul, ModelCharges.lab_smul, ModelCharges.lab_add]
  congr 1
  · module
  · simp

theorem p_lab (hT : Core T) (Di : Ward.Dictionary) (M : Model T) (i : Fin 2) (d : XuGap.WeylPair) (V : T.L) (z : ℂ) :
    M.F.rightHook.p i d (lab T V z) = lab T ((-I) • ∑ β', ∑ β, (eps i β' * (d 0 * eps 0 β + d 1 * eps 1 β)) •
      T.dd β β' V) 0 := by
  obtain ⟨-, -, -, -, -, D, -⟩ := Di T hT M
  change (d 0 • M.F.deriv i 0 + d 1 • M.F.deriv i 1) (lab T V z) = _
  have e (β β' : Fin 2) : ∑ μ, (-I * tm μ β β') • T.der μ V = (-I) • T.dd β β' V := by
    simp only [Theory.dd, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, D, D, ModelCharges.lab_smul, ModelCharges.lab_smul,
    ModelCharges.lab_add]
  simp only [e, Fin.sum_univ_two]
  congr 1
  · module
  · simp

/-- `Q_i X = c_X Q_i s`, whatever the offset. As in `WardProof/Dictionary`. -/
theorem QX (h : Core T) (M : Model T) (i : Fin 2) : M.F.Q i M.F.X = M.F.cX • M.F.Q i (lab T T.φb 0) := by
  have pe : T.par T.φb = T.φb := (h.φ_scalar _).2
  refine M.F.detects fun f t => ?_
  rw [map_smul, M.F.hQ, M.F.hQ, M.F.hX]
  have s0 (p : Bool) : M.F.smear f p (lab T T.φb 0) = if p then 0 else (M.F.fz f).scalar := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    rw [M.smear f p _ 0 v (ModelCharges.low M v) rfl, ite_self, ModelCharges.ext_apply]
    cases p
    · simp only [Bool.false_eq_true, if_false]
      rw [M.scalar f v (ModelCharges.low M v) rfl]
      have : part T false T.φb = T.φb := by simp [part, pe]; module
      rw [this]; simp
    · have : part T true T.φb = 0 := by simp [part, pe]
      rw [this]; simp
  rw [s0]
  cases t
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, XuGap.anomaly, map_add, map_smul, M.F.common]
    simp [XuGap.Superalgebra.undotted, XuGap.rotatedAction_one]

theorem cX_eq (h : Core T) (M : Model T) : M.F.cX = -(2 / 3) * T.r * M.c := by
  have a := M.F.anomaly_eq 0
  have j (i k) : M.F.J i k = lab T (ModelLabels.UJ T M.c i k) 0 := M.current i k
  rw [QX h M, j, j, ModelCharges.bar_lab M h, ModelCharges.bar_lab M h, ModelCharges.Q_lab M h, ModelCharges.lab_sub,
    ModelLabels.constraint h, ModelCharges.lab_smul] at a
  have e : lab T ((-(2 / 3) * T.r * M.c - M.F.cX) • ModelLabels.UQ T (ModelCharges.qq T) 0 T.φb) 0 = 0 := by
    have : lab T ((-(2 / 3) * T.r * M.c) • ModelLabels.UQ T (ModelCharges.qq T) 0 T.φb) 0 -
        lab T (M.F.cX • ModelLabels.UQ T (ModelCharges.qq T) 0 T.φb) 0 = 0 := by
      rw [sub_eq_zero]; simpa using a
    rw [ModelCharges.lab_sub, sub_zero, ← sub_smul] at this
    exact this
  rcases smul_eq_zero.mp (ModelCharges.lab_zero h _ e) with g | g
  · exact (sub_eq_zero.mp g).symm
  · exfalso
    have q0 : ModelCharges.qq T ≠ 0 := fun z => by have := ModelCharges.qq_sq h; simp [z] at this
    have : ModelCharges.qq T • T.lamb 1 = 0 := by simpa [ModelLabels.UQ, eps, Fin.sum_univ_two, Theory.lamb] using g
    have l := (smul_eq_zero.mp this).resolve_left q0
    exact h.Fb_ne (by simp [Theory.Fb, l])

/-- one row of the current, in any polarization -/
theorem slot (hT : Core T) (M : Model T) (i : Fin 2) (d : XuGap.WeylPair) :
    (-1 / (2 * M.F.cX)) • M.F.rightHook.q d (M.F.rightHook.j i d) =
      lab T (k' T • ∑ β', ∑ β, (eps i β' * (d 0 * eps 0 β + d 1 * eps 1 β)) • T.bi (az T d) β β') 0 := by
  have r0 := hT.r_ne
  have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast hT.a_pos.ne'
  have c0 : (M.c : ℂ) ≠ 0 := by exact_mod_cast M.c_ne
  have e (β β' : Fin 2) : T.bi (az T d) β β' =
      (3 / (2 * T.r * T.a) : ℂ) • (d 0 • T.δ 1 (T.bi T.R β β') - d 1 • T.δ 0 (T.bi T.R β β')) := by
    simp only [az, Theory.bi, map_sum, map_smul, Finset.smul_sum, smul_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    module
  have j : M.F.rightHook.j i d = lab T ((M.c : ℂ) • ∑ β', ∑ β, (eps i β' * (d 0 * eps 0 β + d 1 * eps 1 β)) •
      T.bi T.R β β') 0 := by
    change d 0 • M.F.J i 0 + d 1 • M.F.J i 1 = _
    rw [M.current, M.current, ModelCharges.lab_smul, ModelCharges.lab_smul, ModelCharges.lab_add]
    simp only [Fin.sum_univ_two]
    congr 1
    · module
    · simp
  have k : (-1 / (2 * M.F.cX)) * ModelCharges.qq T * M.c = -(k' T * (3 / (2 * T.r * T.a))) := by
    rw [cX_eq hT, k']; field_simp; ring
  rw [j, q_lab hT, ModelCharges.lab_smul, mul_zero]
  congr 1
  generalize hX : ∑ β', ∑ β, (eps i β' * (d 0 * eps 0 β + d 1 * eps 1 β)) • T.bi T.R β β' = X
  have r : ∑ β', ∑ β, (eps i β' * (d 0 * eps 0 β + d 1 * eps 1 β)) • T.bi (az T d) β β' =
      (3 / (2 * T.r * T.a) : ℂ) • (d 0 • T.δ 1 X - d 1 • T.δ 0 X) := by
    rw [← hX]
    simp only [e, map_sum, map_smul, Fin.sum_univ_two, map_add]
    module
  rw [r, map_smul, map_smul]
  have : (-1 / (2 * M.F.cX)) • ModelCharges.qq T • (d 1 • (M.c : ℂ) • T.δ 0 X - d 0 • (M.c : ℂ) • T.δ 1 X) =
      ((-1 / (2 * M.F.cX)) * ModelCharges.qq T * M.c) • (d 1 • T.δ 0 X - d 0 • T.δ 1 X) := by module
  rw [this, k]
  module

/-- the current along `u` from its two rows -/
theorem ray_rows (M : Model T) (u : XuGap.WeylPair) : M.F.rayCurrent u =
    ∑ i, u i • (-1 / (2 * M.F.cX)) • M.F.rightHook.q (conj u) (M.F.rightHook.j i (conj u)) := by
  rw [M.F.slot_ray, Fin.sum_univ_two]; rfl

/-! ### The turn from `e₀` to `u` -/
variable (Fr : Frame M) {u : XuGap.WeylPair} (hu : XuGap.spinRay u 0 = 1)

include hu in
theorem unit_sum : u 0 * conj (u 0) + u 1 * conj (u 1) = 1 := by
  rw [XuGap.spinRay_time] at hu
  rw [Complex.mul_conj, Complex.mul_conj, ← ofReal_add, hu, ofReal_one]

theorem rot_val : (Fr.B.rest hu).rot.1 = !![u 0, u 1; -conj (u 1), conj (u 0)] := by
  have n := unit_sum hu
  have f := (Fr.B.rest hu).align 0
  have s := (Fr.B.rest hu).align 1
  rw [Fr.matrix] at f s
  generalize (Fr.B.rest hu).rot.1 = A at f s ⊢
  have f0 := congrFun f 0
  have f1 := congrFun f 1
  have s0 := congrFun s 0
  have s1 := congrFun s 1
  simp [XuGap.spinAxes, XuGap.oppositeColumn, XuGap.spinUnit, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at f0 f1 s0 s1
  have c {x y : ℂ} (h : conj x = conj y) : x = y := (starRingEnd ℂ).injective h
  ext i j
  fin_cases i <;> fin_cases j <;> refine c ?_ <;> simp
  · linear_combination conj (u 0) * f0 - u 1 * s0 - conj (A 0 0) * n
  · linear_combination conj (u 1) * f0 + u 0 * s0 - conj (A 0 1) * n
  · linear_combination conj (u 0) * f1 - u 1 * s1 - conj (A 1 0) * n
  · linear_combination conj (u 1) * f1 + u 0 * s1 - conj (A 1 1) * n

/-- the turn from `e₀` to `u`, on labels -/
def gg : SL2 × SL2 := ((Fr.B.rest hu).rot, ⟨(Fr.B.rest hu).rot.1.map conj, (ModelLorentz.cA _).2⟩)
theorem gg_fst : (gg Fr hu).1.1 = !![u 0, u 1; -conj (u 1), conj (u 0)] := rot_val Fr hu
theorem gg_snd : (gg Fr hu).2.1 = !![conj (u 0), conj (u 1); -u 1, u 0] := by
  change (Fr.B.rest hu).rot.1.map conj = _
  rw [rot_val]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem gg_unitary : (gg Fr hu).1.1 ∈ unitary M2 ∧ (gg Fr hu).2.1 ∈ unitary M2 := by
  have n := unit_sum hu
  rw [gg_fst, gg_snd]
  constructor <;> refine unitary.mem_iff.mpr ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> first | linear_combination n | ring

theorem act_gg (V : T.L) (z : ℂ) : Fr.R.act (Fr.B.rest hu).rot (lab T V z) = lab T (T.rot (gg Fr hu) V) z :=
  Fr.act _ _ V z rfl
theorem act_gi (V : T.L) (z : ℂ) : Fr.R.act (Fr.B.rest hu).rot⁻¹ (lab T V z) = lab T (T.rot (gg Fr hu)⁻¹ V) z := by
  conv_lhs => rw [← Radial.rot_inv (gg Fr hu) V, ← act_gg, Fr.R.cancel]

/-- the odd field of the current along `u` -/
def ρ : T.L := T.rot (gg Fr hu)⁻¹ (k' T • T.bi T.abar 1 1)
theorem ρ_dim (hT : Core T) : ρ Fr hu ∈ T.dim 7 := by
  refine hT.rot_dim _ _ _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ ?_))
  exact Submodule.smul_mem _ _ (hT.δ_dim 1 6 _ (hT.R_dim μ)).1

theorem par_bi (hT : Core T) (α α') : T.par (T.bi T.R α α') = T.bi T.R α α' := by
  have : ((-1 : SL2)⁻¹).1 = -1 := by rw [inv_neg, inv_one]; rfl
  rw [Theory.par, hT.R_vector, this]
  fin_cases α <;> fin_cases α' <;> simp [Fin.sum_univ_two, Matrix.one_apply]

theorem ρ_par (hT : Core T) : T.par (ρ Fr hu) = -ρ Fr hu := by
  have e : T.bi T.abar 1 1 = (3 / (2 * T.r * T.a)) • T.δ 1 (T.bi T.R 1 1) := by
    simp only [Theory.abar, Theory.bi, map_sum, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [ρ, par_rot, ← map_neg, e]
  simp only [map_smul, par_δ hT, par_bi hT, smul_neg]

/-! ### The operators at `u` -/
theorem conj_unit : conj (XuGap.spinUnit 0) = XuGap.spinUnit 0 := by
  ext i; simp [XuGap.spinUnit, Pi.single_apply]

/-- the current along `e₀` -/
theorem ray0 (hT : Core T) (M : Model T) :
    M.F.rayCurrent (XuGap.spinUnit 0) = lab T (k' T • T.bi T.abar 1 1) 0 := by
  rw [ray_rows, conj_unit]
  simp only [slot hT, az_unit, Fin.sum_univ_two]
  simp [XuGap.spinUnit, eps]
theorem ray0' (hT : Core T) (M : Model T) : M.F.rayCurrent (XuGap.spinUnit 0) =
    lab T (-(ModelCharges.qq T * T.a / 2) • ∑ β', ∑ β, (eps 0 β' * eps 0 β) • T.bi T.abar β β') 0 := by
  rw [ray0 hT, k']; simp [Fin.sum_univ_two, eps]

theorem ray (hT : Core T) (RC : Stmt.RotationCovariance) (Di : Ward.Dictionary) :
    M.F.rayCurrent u = lab T (ρ Fr hu) 0 := by
  rw [← Fr.R.cancel (Fr.B.rest hu).rot (M.F.rayCurrent u), (Fr.B.rest hu).current, ray0 hT, act_gi]; rfl

theorem null (hT : Core T) (RC : Stmt.RotationCovariance) (Di : Ward.Dictionary) (V : T.L) (z : ℂ) :
    M.F.nullD u (lab T V z) = lab T (T.rot (gg Fr hu)⁻¹ ((-I) • T.dd 1 1 (T.rot (gg Fr hu) V))) 0 := by
  rw [← Fr.R.cancel (Fr.B.rest hu).rot (M.F.nullD u _), (Fr.B.rest hu).derivative, act_gg, ← act_gi]
  congr 1
  rw [XuGap.PointMultiplet.nullD, conj_unit, LinearMap.sum_apply, Fin.sum_univ_two, LinearMap.smul_apply, LinearMap.smul_apply,
    p_lab hT Di, p_lab hT Di]
  simp [XuGap.spinUnit, eps, Fin.sum_univ_two]

theorem q (hT : Core T) (RC : Stmt.RotationCovariance) (Di : Ward.Dictionary) (V : T.L) (z : ℂ) :
    M.F.rightHook.q (XuGap.oppositeColumn u) (lab T V z) =
      lab T (T.rot (gg Fr hu)⁻¹ (ModelCharges.qq T • T.δ 0 (T.rot (gg Fr hu) V))) 0 := by
  rw [← Fr.R.cancel (Fr.B.rest hu).rot (M.F.rightHook.q _ _), (Fr.B.rest hu).charge, act_gg, ← act_gi, q_lab hT]
  simp [XuGap.spinUnit]

/-! ### The turn of vectors -/
/-- Two families that differ by a rotation of their bispinor index have the same contractions up to the turn. -/
theorem contract (g : SL2 × SL2) (X Y : Fin 4 → T.L) (η η' : E4) (e : euc η' = g.1.1 * euc η * g.2.1ᵀ)
    (h : ∀ α α', T.bi Y α α' = ∑ β, ∑ β', ((g.1⁻¹).1 α β * (g.2⁻¹).1 α' β') • T.bi X β β') :
    ∑ μ, (η μ : ℂ) • Y μ = ∑ μ, (η' μ : ℂ) • X μ := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  let y : Fin 4 → ℂ := fun μ => ℓ (Y μ)
  let x : Fin 4 → ℂ := fun μ => ℓ (X μ)
  have k : eucC y = g.1.1.adjugate * eucC x * g.2.1.adjugateᵀ := by
    ext α α'
    have := congrArg ℓ (h α α')
    simp only [Theory.bi, map_sum, map_smul, smul_eq_mul, Matrix.SpecialLinearGroup.coe_inv] at this
    have l (w : Fin 4 → T.L) (β β') : eucC (fun μ => ℓ (w μ)) β β' = ∑ μ, tm μ β β' * ℓ (w μ) := by
      simp [eucC, Matrix.sum_apply, mul_comm]
    rw [l]
    refine this.trans ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, x, l]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have a : ∑ μ, (η μ : ℂ) * y μ = ∑ μ, (η' μ : ℂ) * x μ := by
    rw [← Pairs.pr_eucC, ← Pairs.pr_eucC, ← Pairs.euc_eucC, ← Pairs.euc_eucC, e, Pairs.pr_act, k]
  simpa [map_sum, map_smul, sub_eq_zero, x, y] using a

theorem δ_turn (hT : Core T) (RC : Stmt.RotationCovariance) (V : T.L) :
    T.rot (gg Fr hu) (conj (u 0) • T.δ 1 V - conj (u 1) • T.δ 0 V) = T.δ 1 (T.rot (gg Fr hu) V) := by
  have n := unit_sum hu
  have i : ((gg Fr hu).1⁻¹).1 = !![conj (u 0), -u 1; conj (u 1), u 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, gg_fst, Matrix.adjugate_fin_two_of]; simp
  have r (α) : T.rot (gg Fr hu) (T.δ α V) = _ := (RC T hT (gg Fr hu).1 (gg Fr hu).2 V).2.1 α
  simp only [map_sub, map_smul, r, Fin.sum_univ_two, i]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change _ = T.δ 1 (T.rot (gg Fr hu) V)
  linear_combination (norm := module) n • T.δ 1 (T.rot (gg Fr hu) V)

theorem az_turn (hT : Core T) (RC : Stmt.RotationCovariance) (η η' : E4)
    (e : euc η' = (gg Fr hu).1.1 * euc η * (gg Fr hu).2.1ᵀ) :
    T.rot (gg Fr hu) (∑ μ, (η μ : ℂ) • az T (conj u) μ) = ∑ μ, (η' μ : ℂ) • T.abar μ := by
  have s : T.rot (gg Fr hu) (∑ μ, (η μ : ℂ) • az T (conj u) μ) =
      ∑ μ, (η μ : ℂ) • ((3 / (2 * T.r * T.a) : ℂ) • T.δ 1 (T.rot (gg Fr hu) (T.R μ))) := by
    simp only [map_sum, map_smul, az]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← δ_turn Fr hu hT RC]; rfl
  rw [s]
  refine contract (gg Fr hu) T.abar _ η η' e fun α α' => ?_
  have b (X : Fin 4 → T.L) (β β') : T.bi (fun μ => (3 / (2 * T.r * T.a) : ℂ) • T.δ 1 (X μ)) β β' =
      (3 / (2 * T.r * T.a) : ℂ) • T.δ 1 (T.bi X β β') := by
    simp only [Theory.bi, map_sum, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  have b' (β β') : T.bi T.abar β β' = (3 / (2 * T.r * T.a) : ℂ) • T.δ 1 (T.bi T.R β β') := b T.R β β'
  have v : T.bi (fun μ => T.rot (gg Fr hu) (T.R μ)) α α' = T.rot (gg Fr hu) (T.bi T.R α α') := by
    simp only [Theory.bi, map_sum, map_smul]
  have R := hT.R_vector (gg Fr hu).1 (gg Fr hu).2 α α'
  change T.rot (gg Fr hu) _ = _ at R
  rw [b, v, R]
  simp only [b', map_sum, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- a spatial direction normal to the ray of `u` turns into the `(1,2)` plane -/
theorem plane (w w' : E4) (e : euc w' = (gg Fr hu).1.1 * euc w * (gg Fr hu).2.1ᵀ) (h0 : w 0 = 0)
    (hw : ⟪w, XuGap.spinRay u⟫_ℝ = 0) : w' 0 = 0 ∧ w' 3 = 0 := by
  have s := XuGap.spinRay_pair w u
  rw [hw, XuGap.spinSymbol, h0] at s
  have k := congrFun (congrFun e 0) 0
  rw [gg_fst, gg_snd, Pole.euc_val, Pole.euc_val, h0] at k
  simp [Matrix.mul_apply, Fin.sum_univ_two] at k s
  have z : (w' 0 : ℂ) - I * w' 3 = 0 := by
    rw [k]; linear_combination I * s - (u 0 * conj (u 1) * w 2 - u 1 * conj (u 0) * w 2) * I_sq
  have a := congrArg Complex.re z
  have b := congrArg Complex.im z
  simp at a b
  exact ⟨a, b⟩

/-! ### The boost -/
/-- the boost along the third axis -/
def bb (t : ℝ) : SL2 × SL2 :=
  let b : SL2 := ⟨!![(Real.exp (t / 2) : ℂ), 0; 0, (Real.exp (-t / 2) : ℂ)], by
    rw [Matrix.det_fin_two_of, ← ofReal_mul, ← Real.exp_add]; simp [neg_div]⟩
  (b, b)

theorem act_pull (t : ℝ) (V : T.L) (z : ℂ) : Fr.R.pull t (lab T V z) = lab T (T.rot (bb t) V) z := by
  have f := Fr.B.forward_symbol t
  have g : (Fr.B.forward t).1.map conj = !![((Real.exp (t / 2) : ℝ) : ℂ)⁻¹, 0; 0, ((Real.exp (t / 2) : ℝ) : ℂ)] := by
    ext i j
    have := congrFun (congrArg (fun X : Module.End ℂ XuGap.WeylPair => X (XuGap.spinUnit j)) f) i
    beta_reduce at this
    rw [Fr.matrix] at this
    fin_cases i <;> fin_cases j <;>
      simpa [XuGap.spinUnit, XuGap.longSpin, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have g' : (Fr.B.forward t).1 = !![((Real.exp (t / 2) : ℝ) : ℂ)⁻¹, 0; 0, ((Real.exp (t / 2) : ℝ) : ℂ)] := by
    have := congrArg (fun X : M2 => X.map conj) g
    ext i j
    have := congrFun (congrFun this i) j
    fin_cases i <;> fin_cases j <;> simpa [← Complex.ofReal_exp] using this
  have k : ((Fr.B.forward t)⁻¹).1 = (bb t).1.1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, g', Matrix.adjugate_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bb, neg_div, Complex.exp_neg]
  have k1 : (Fr.B.forward t)⁻¹ = (bb t).1 := Subtype.ext k
  rw [XuGap.PointLorentz.pull, k1]
  refine Fr.act _ (bb t).2 V z ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bb, ← Complex.ofReal_exp, -Complex.ofReal_exp]

theorem act (h : Fr.R.Weights) (t : ℝ) (V : T.L) (z : ℂ) :
    ((Fr.B.rest hu).pointBoost Fr.P h).act t (lab T V z) =
      lab T (T.rot (gg Fr hu)⁻¹ (T.rot (bb t) (T.rot (gg Fr hu) V))) z := by
  change Fr.R.act (Fr.B.rest hu).rot⁻¹ (Fr.R.pull t (Fr.R.act (Fr.B.rest hu).rot (lab T V z))) = _
  rw [act_gg, act_pull, act_gi]
theorem parity (h : Fr.R.Weights) (V : T.L) (z : ℂ) :
    ((Fr.B.rest hu).pointBoost Fr.P h).parity (lab T V z) = lab T (T.par V) z := Fr.sign V z

end GoT.WardLib.SheetRay
