import GoT.Stmt.AdjointAlgebra
import GoT.Stmt.RotationCovariance
import GoT.Stmt.StaticField
import GoT.Stmt.VacuumValue
import GoT.Stmt.LabelAlgebra
import WardLib.LabelBasics
import WardDag.RotationAct
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT.WardProof.RotationAct
open GoT WardLib
variable {T : Theory}

def g0 (t : ℝ) : SL2 := ⟨!![(Real.exp (t / 2) : ℂ), 0; 0, (Real.exp (-t / 2) : ℂ)], by
  rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, sub_zero]
  rw [← ofReal_mul, ← Real.exp_add]; norm_num [show t / 2 + -t / 2 = 0 by ring]⟩

theorem g0_zero : g0 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [g0]

theorem diff (h : Core T) (V) (ℓ : T.L →ₗ[ℂ] ℂ) : DifferentiableAt ℝ (fun t => ℓ (T.rot (1, g0 t) V)) 0 := by
  obtain ⟨p, hp⟩ := h.rot_poly V ℓ
  simp only [hp]
  clear hp
  have key : ∀ i : Bool × Fin 2 × Fin 2, DifferentiableAt ℝ
      (fun t : ℝ => (if i.1 then (1 : SL2).1 i.2.1 i.2.2 else (g0 t).1 i.2.1 i.2.2)) 0 := by
    have e (c : ℝ) : DifferentiableAt ℝ (fun t : ℝ => ((Real.exp (c * t) : ℝ) : ℂ)) 0 :=
      (Complex.ofRealCLM.differentiableAt).comp (0 : ℝ) (f := fun t : ℝ => Real.exp (c * t)) (by fun_prop)
    rintro ⟨a, i, j⟩
    cases a
    · simp only [Bool.false_eq_true, if_false]
      fin_cases i <;> fin_cases j
      · convert e (1/2) using 3; simp [g0]; ring_nf
      · simp [g0]
      · simp [g0]
      · convert e (-1/2) using 3; simp [g0]; ring_nf
    · simp
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (key i)

theorem ex_der (h : Core T) (V) : ∃ W, (∀ n, V ∈ T.dim n → W ∈ T.dim n) ∧
    ∀ ℓ : T.L →ₗ[ℂ] ℂ, HasDerivAt (fun t => ℓ (T.rot (1, g0 t) V)) (ℓ W) 0 := by
  -- uniqueness makes one dimension enough
  have one (n) (hV : V ∈ T.dim n) : ∃ W ∈ T.dim n,
      ∀ ℓ : T.L →ₗ[ℂ] ℂ, HasDerivAt (fun t => ℓ (T.rot (1, g0 t) V)) (ℓ W) 0 := by
    haveI := h.dim_finite n
    let b := Module.finBasis ℂ (T.dim n)
    choose c hc using fun i => LinearMap.exists_extend (b.coord i)
    have hc' (i) (x : T.dim n) : c i x = b.repr x i := by
      rw [← Basis.coord_apply, ← hc i]; rfl
    refine ⟨∑ i, (deriv (fun t => c i (T.rot (1, g0 t) V)) 0) • (b i : T.L),
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2, fun ℓ => ?_⟩
    have e (t : ℝ) : ℓ (T.rot (1, g0 t) V) = ∑ i, c i (T.rot (1, g0 t) V) * ℓ (b i) := by
      have k := b.sum_repr ⟨T.rot (1, g0 t) V, h.rot_dim _ _ _ hV⟩
      have k' := congrArg (fun x : T.dim n => ℓ (x : T.L)) k
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul, ← hc'] at k'
      exact k'.symm
    simp only [e, map_sum, map_smul, smul_eq_mul]
    exact HasDerivAt.sum fun i _ => (diff h V (c i)).hasDerivAt.mul_const _
  obtain ⟨n, hn⟩ := h.dim_top V
  obtain ⟨W, -, hW⟩ := one n hn
  refine ⟨W, fun m hm => ?_, hW⟩
  obtain ⟨W', hW', k⟩ := one m hm
  have : W = W' := by
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro ℓ
    rw [map_sub, (hW ℓ).unique (k ℓ), sub_self]
  exact this ▸ hW'

theorem static_vev (h : Core T) (SF : Stmt.StaticField) (vev : T.L →ₗ[ℂ] ℂ)
    (e : ∀ V (h : Test), ⟪(T.Ω : T.H), (T.field V h T.Ω : T.H)⟫_ℂ = vev V * ∫ x, h x) {V} (s : T.Static V)
    (f : Test) : T.field V f = (vev V * ∫ x, f x) • (1 : Module.End ℂ T.U.smooth) := by
  obtain ⟨c, hc⟩ := SF T h V s
  rw [← e, hc]
  congr 1
  simp [inner_smul_right, inner_self_eq_norm_sq_to_K, h.vacuum_norm]

end GoT.WardProof.RotationAct

namespace GoT
open WardLib WardProof.RotationAct in
theorem WardProof.RotationAct (AA : Stmt.AdjointAlgebra) (RC : Stmt.RotationCovariance) (SF : Stmt.StaticField)
    (VV : Stmt.VacuumValue) (L : Stmt.LabelAlgebra) : Ward.RotationAct := fun T h => by
  choose act ad aw using ex_der (T := T) h
  have uni {V W} (k : ∀ ℓ : T.L →ₗ[ℂ] ℂ, HasDerivAt (fun t => ℓ (T.rot (1, g0 t) V)) (ℓ W) 0) : act V = W :=
    dual_ext fun ℓ => (aw V ℓ).unique (k ℓ)
  obtain ⟨vev, e, -, vδ, vr, -⟩ := VV T h
  have pd {f : ℝ → SL2} (hf : ∀ t, (f t).1 = !![(Real.exp (t / 2) : ℂ), 0; 0, (Real.exp (-t / 2) : ℂ)]) :
      f = g0 := funext fun t => Subtype.ext (hf t)
  let act' : Module.End ℂ T.L :=
    { toFun := act
      map_add' := fun V W => uni fun ℓ => by simpa only [map_add] using (aw V ℓ).add (aw W ℓ)
      map_smul' := fun c V => uni fun ℓ => by simpa using (aw V ℓ).const_mul c }
  refine ⟨act', fun g hg V ℓ => ?_, fun n V hV => ad V n hV, fun V hV => uni fun ℓ => ?_, fun α V => uni fun ℓ => ?_,
    fun A V => uni fun ℓ => ?_, fun y hy => ?_⟩
  · rw [pd hg]; exact aw V ℓ
  · have r (t) : T.rot (1, g0 t) V = V := by
      have s : T.Static (T.rot (1, g0 t) V) := by
        have dd0 (α α') : T.dd α α' V = 0 := by simp [Theory.dd, hV _]
        have d1 (g : SL2 × SL2) (α α') : T.dd α α' (T.rot g V) = 0 := by
          have k := fun γ γ' => (RC T h g⁻¹.1 g⁻¹.2 (T.rot g V)).1 γ γ'
          have z : T.rot g⁻¹ (T.rot g V) = V := by
            rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
          have inj (X) (hX : T.rot g⁻¹ X = 0) : X = 0 := by
            have := congrArg (T.rot g) hX
            rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, map_zero] at this
          apply inj
          have := k α α'
          rw [show ((g⁻¹.1, g⁻¹.2) : SL2 × SL2) = g⁻¹ from rfl, z] at this
          rw [this]; simp [dd0]
        have a := d1 (1, g0 t) 0 0
        have b := d1 (1, g0 t) 0 1
        have c := d1 (1, g0 t) 1 0
        have d := d1 (1, g0 t) 1 1
        generalize T.rot (1, g0 t) V = X at a b c d
        simp only [Theory.dd, Fin.sum_univ_four, LinearMap.add_apply, LinearMap.smul_apply] at a b c d
        simp [tm, pauli] at a b c d
        intro μ
        fin_cases μ
        · change T.der 0 X = 0
          linear_combination (norm := (match_scalars <;> ring_nf <;> simp)) (1/2:ℂ) • a + (1/2:ℂ) • d
        · change T.der 1 X = 0
          linear_combination (norm := (match_scalars <;> ring_nf <;> simp)) (I/2:ℂ) • b + (I/2:ℂ) • c
        · change T.der 2 X = 0
          linear_combination (norm := (match_scalars <;> ring_nf <;> simp)) (-1/2:ℂ) • b + (1/2:ℂ) • c
        · change T.der 3 X = 0
          linear_combination (norm := (match_scalars <;> ring_nf <;> simp)) (I/2:ℂ) • a - (I/2:ℂ) • d
      refine eq_of_field h fun f => ?_
      rw [static_vev h SF vev e s, static_vev h SF vev e hV, vr]
    simpa only [r, map_zero] using hasDerivAt_const (0:ℝ) (ℓ V)
  · have k (t) : T.rot (1, g0 t) (T.δ α V) = T.δ α (T.rot (1, g0 t) V) := by
      rw [(RC T h _ _ _).2.1]; fin_cases α <;> simp [Fin.sum_univ_two]
    simp only [k]; exact aw V (ℓ ∘ₗ T.δ α)
  · have k (t) : T.rot (1, g0 t) (T.rot (A, 1) V) = T.rot (A, 1) (T.rot (1, g0 t) V) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]; simp
    simp only [k]; exact aw V (ℓ ∘ₗ T.rot (A, 1))
  · have z : T.δ 0 y = 0 := eq_of_field h fun f => by
      rw [static_vev h SF vev e hy, (vδ 0 y).1, zero_mul, zero_smul, map_zero]; rfl
    obtain ⟨inv, -, -, sδ, sr⟩ := AA T h
    obtain ⟨n, hn⟩ := h.dim_top y
    have cl : T.δb 0 (T.star y) = 0 := by
      have := (sδ 0 (T.par y)).1
      rw [show T.par (T.par y) = y from par_par y] at this
      rw [← this, show T.δ 0 (T.par y) = -T.par (T.δ 0 y) by rw [((L T h).2.1 0 y).1, neg_neg], z]; simp
    have ex (t) : ∃ W ∈ T.dim n, T.rot (1, g0 t) y - y = T.δ 0 W := by
      obtain ⟨W, hW, eW⟩ := h.rotation_trivial n _ (h.star_dim _ _ (h.dim_mono n.le_succ hn)) cl (g0 t)
      refine ⟨T.star (T.par W), h.star_dim _ _ (h.rot_dim _ _ _ hW), ?_⟩
      have c1 : (g0 t).1 = (g0 t).1.map conj := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [g0, -ofReal_exp]
      have c2 : (1 : SL2).1 = (1 : SL2).1.map conj := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have := congrArg T.star eW
      rwa [map_sub, sr _ _ _ _ _ c1 c2, inv, (sδ 0 W).2] at this
    by_contra hne
    have hP : act y ∉ (T.dim n).map (T.δ 0) := fun ⟨x, _, hx⟩ => hne ⟨x, hx⟩
    obtain ⟨ℓ, l1, l2⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hP inferInstance
    have k (t) : ℓ (T.rot (1, g0 t) y) = ℓ y := by
      obtain ⟨W, hW, eW⟩ := ex t
      have : ℓ (T.δ 0 W) = 0 := by
        have := Submodule.mem_map_of_mem (f := ℓ) (Submodule.mem_map_of_mem (f := T.δ 0) hW)
        rwa [l2, Submodule.mem_bot] at this
      rw [← sub_eq_zero, ← map_sub, eW, this]
    have := aw y ℓ
    simp only [k] at this
    exact l1 (this.unique (hasDerivAt_const _ _))
end GoT
