import WardLib.Spread
import GoT.Stmt.ExpansionCompatible
import GoT.Stmt.FieldTranslation
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory

/-! Radial coefficients at the time-zero direction `e₁`, and the transport to all directions. Used by N5. -/
namespace GoT.WardProof.Radial
open Theory Spread

variable {T : Theory}

/-- The same expansion for labels of lower dimension. -/
def res (h : Core T) {N M : ℕ} (S : T.ShortDistance N M) {n m : ℕ} (hn : n ≤ N) (hm : m ≤ M) :
    T.ShortDistance n m where
  order := S.order
  weight := S.weight
  δ := S.δ
  δ_pos := S.δ_pos
  c := S.c
  D := S.D
  D_mem x y V hV W hW := S.D_mem x y V (h.dim_mono hn hV) W (h.dim_mono hm hW)
  r₀ := S.r₀
  r₀_pos := S.r₀_pos
  remainder κ V hV W hW := S.remainder κ V (h.dim_mono hn hV) W (h.dim_mono hm hW)
  growth κ V hV W hW := S.growth κ V (h.dim_mono hn hV) W (h.dim_mono hm hW)
  continuous κ V hV W hW := S.continuous κ V (h.dim_mono hn hV) W (h.dim_mono hm hW)
  covariant A B hA hB x y x' y' hx hy V hV W hW :=
    S.covariant A B hA hB x y x' y' hx hy V (h.dim_mono hn hV) W (h.dim_mono hm hW)

def e₁ : E4 := EuclideanSpace.single 1 1
theorem e₁_norm : ‖e₁‖ = 1 := by simp [e₁]
theorem e₁_zero (s : ℝ) : ((s / 2) • e₁) 0 = 0 ∧ (-((s / 2) • e₁)) 0 = 0 := by simp [e₁]

theorem shape {w : E4} (hw : ‖w‖ = 1) (S0 : ℝ) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ S0) :
    ((s / 2) • w, -((s / 2) • w)) ∈ Theory.Shape (1 / 2) S0 ∧ dist ((s / 2) • w) (-((s / 2) • w)) = s := by
  have nm : ‖(s / 2) • w‖ = s / 2 := by
    rw [norm_smul, hw, mul_one, Real.norm_of_nonneg (by positivity)]
  have di : dist ((s / 2) • w) (-((s / 2) • w)) = s := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, nm]; norm_num; ring
  refine ⟨⟨fun e => ?_, ?_, ?_, ?_⟩, di⟩
  · have e' : (s / 2) • w = -((s / 2) • w) := e
    rw [← e', dist_self] at di; exact s0.ne di
  · change dist ((s / 2) • w) (-((s / 2) • w)) ≤ S0; rw [di]; exact s1
  · change ‖(s / 2) • w‖ ≤ _ * dist ((s / 2) • w) (-((s / 2) • w)); rw [di, nm]; linarith
  · change ‖-((s / 2) • w)‖ ≤ _ * dist ((s / 2) • w) (-((s / 2) • w)); rw [di, norm_neg, nm]; linarith

theorem pow_of_negligible {Z : E4 → E4 → T.L} (H : T.Negligible Z) (ℓ : T.L →ₗ[ℂ] ℂ)
    (l0 : ∀ V, T.Static V → ℓ V = 0) : Pow fun s => ℓ (Z ((s / 2) • e₁) (-((s / 2) • e₁))) := by
  obtain ⟨C, δ, r, d0, r0, hC⟩ := H (1 / 2) ℓ l0
  refine ⟨C, δ, r, d0, r0, fun s s0 sr => ?_⟩
  obtain ⟨a, b⟩ := shape e₁_norm r s0 sr
  have := hC _ _ a (e₁_zero s).1 (e₁_zero s).2
  rwa [b] at this

/-- `⟨Ω, φ_V(f) φ_W(g) Ω⟩`. -/
def two (T : Theory) (V W : T.L) (f g : Test) : ℂ :=
  ⟪(T.Ω : T.H), (T.field V f (T.field W g T.Ω) : T.H)⟫_ℂ

section Vac
variable (h : Core T) {vev : T.L →ₗ[ℂ] ℂ}
    (hv : ∀ V (h : Test), ⟪(T.Ω : T.H), (T.field V h T.Ω : T.H)⟫_ℂ = vev V * ∫ x, h x)
include h hv

theorem vac {n m : ℕ} (S : T.ShortDistance n m) {V W : T.L} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) :
    ∃ C : ℝ, ∀ s, 0 < s → s ≤ S.r₀ (1 / 2) → ∀ f g : ℕ → Test, ShrinksTo ((s / 2) • e₁) f →
      ShrinksTo (-((s / 2) • e₁)) g → ∀ t > 0, ∀ᶠ j in atTop,
        ‖two T V W (f j) (g j) - (S.cAt V W s e₁ + vev (S.dAt V W s e₁))‖ ≤ C * s ^ S.δ + t := by
  obtain ⟨C, hC⟩ := S.remainder (1 / 2) V hV W hW
  refine ⟨C * ‖(T.U.energy S.weight T.Ω : T.H)‖ * ‖(T.U.energy S.weight T.Ω : T.H)‖,
    fun s s0 sr f g hf hg t t0 => ?_⟩
  obtain ⟨e, he⟩ := Probe.shr 0
  obtain ⟨a, b⟩ := shape e₁_norm _ s0 sr
  refine (hC _ _ a (e₁_zero s).1 (e₁_zero s).2 f g e hf hg he T.Ω T.Ω t t0).mono fun j hj => ?_
  rw [b, Submodule.coe_sub, Submodule.coe_sub, inner_sub_right, inner_sub_right, hv, (he j).2.1,
    Submodule.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, h.vacuum_norm] at hj
  refine (le_of_eq ?_).trans (hj.trans_eq (by ring))
  congr 1
  simp only [two, Theory.ShortDistance.cAt, Theory.ShortDistance.dAt]
  push_cast; ring

theorem vac_two {n m n' m' : ℕ} (S : T.ShortDistance n m) (S' : T.ShortDistance n' m') {V W V' W' : T.L}
    (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) (hV' : V' ∈ T.dim n') (hW' : W' ∈ T.dim m') (b : ℂ) (b1 : ‖b‖ = 1)
    (H : ∀ f g, two T V W f g + b * two T V' W' f g = 0) :
    Pow fun s => (S.cAt V W s e₁ + vev (S.dAt V W s e₁)) + b * (S'.cAt V' W' s e₁ + vev (S'.dAt V' W' s e₁)) := by
  obtain ⟨C, hC⟩ := vac h hv S hV hW
  obtain ⟨C', hC'⟩ := vac h hv S' hV' hW'
  obtain ⟨K, δ, r, K0, d0, r0, hK⟩ := Pow.unif (ι := Bool)
    (u := fun i s => if i then ((C * s ^ S.δ : ℝ) : ℂ) else ((C' * s ^ S'.δ : ℝ) : ℂ)) (by
      intro i
      cases i
      · exact ⟨|C'|, S'.δ, 1, S'.δ_pos, one_pos, fun s s0 _ => by
          have := Real.rpow_nonneg s0.le S'.δ
          simp only [Bool.false_eq_true, if_false, norm_real, norm_mul, Real.norm_eq_abs, abs_of_nonneg this]; rfl⟩
      · exact ⟨|C|, S.δ, 1, S.δ_pos, one_pos, fun s s0 _ => by
          have := Real.rpow_nonneg s0.le S.δ
          simp only [if_true, norm_real, norm_mul, Real.norm_eq_abs, abs_of_nonneg this]; rfl⟩)
  refine ⟨K + K, δ, min r (min (S.r₀ (1 / 2)) (S'.r₀ (1 / 2))), d0,
    lt_min r0 (lt_min (S.r₀_pos _) (S'.r₀_pos _)), fun s s0 hs => ?_⟩
  have sr := hs.trans (min_le_left _ _)
  have s1 := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s2 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨f, hf⟩ := Probe.shr ((s / 2) • e₁)
  obtain ⟨g, hg⟩ := Probe.shr (-((s / 2) • e₁))
  refine le_of_forall_pos_le_add fun t t0 => ?_
  obtain ⟨j, hj, hj'⟩ := ((hC s s0 s1 f g hf hg (t / 2) (by positivity)).and
    (hC' s s0 s2 f g hf hg (t / 2) (by positivity))).exists
  have k := hK true s s0 sr
  have k' := hK false s s0 sr
  simp only [if_true, Bool.false_eq_true, if_false, norm_real] at k k'
  have k := (Real.le_norm_self _).trans k
  have k' := (Real.le_norm_self _).trans k'
  set X := S.cAt V W s e₁ + vev (S.dAt V W s e₁)
  set X' := S'.cAt V' W' s e₁ + vev (S'.dAt V' W' s e₁)
  have e : X + b * X' = -(two T V W (f j) (g j) - X) - b * (two T V' W' (f j) (g j) - X') := by
    linear_combination H (f j) (g j)
  refine (congrArg norm e).le.trans ((norm_sub_le _ _).trans ?_)
  rw [norm_neg, norm_mul, b1, one_mul, add_mul]
  linarith

end Vac

/-- The product rule for vacuum values, for an operator that kills the vacuum on both sides. -/
theorem two_rule (Q : Module.End ℂ T.U.smooth) (d p : Module.End ℂ T.L) (q0 : Q T.Ω = 0)
    (q1 : ∀ v : T.U.smooth, ⟪(T.Ω : T.H), (Q v : T.H)⟫_ℂ = 0)
    (var : ∀ V (f : Test), Q * T.field V f - T.field (p V) f * Q = T.field (d V) f) (V W : T.L) (f g : Test) :
    two T (d V) W f g + 1 * two T (p V) (d W) f g = 0 := by
  have mv (X) (f : Test) (u : T.U.smooth) : T.field (d X) f u = Q (T.field X f u) - T.field (p X) f (Q u) := by
    rw [← var]; rfl
  simp only [two]
  rw [mv V, mv W, q0, map_zero, sub_zero, Submodule.coe_sub, inner_sub_right, q1]
  ring


theorem gen_vac (h : Core T) (e : E4) : T.U.gen e T.Ω = 0 ∧
    ∀ v : T.U.smooth, ⟪(T.Ω : T.H), (T.U.gen e v : T.H)⟫_ℂ = 0 := by
  constructor
  · refine Subtype.ext ?_
    change fderiv ℝ (fun x => T.U.trans x (T.Ω : T.H)) 0 e = 0
    simp only [h.vacuum_trans, fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply]
  · intro v
    have c (x : E4) : ⟪(T.Ω : T.H), T.U.trans x (v : T.H)⟫_ℂ = ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ := by
      conv_lhs => rw [← h.vacuum_trans x]
      exact (T.U.trans x).inner_map_map _ _
    have hv : ContDiff ℝ ∞ fun x => T.U.trans x (v : T.H) := v.2
    have d := ((hv.differentiable (by simp)).differentiableAt (x := (0 : E4))).hasFDerivAt
    have k := ((innerSL ℂ (T.Ω : T.H)).restrictScalars ℝ).hasFDerivAt.comp (0 : E4) d
    have z : HasFDerivAt (fun _ : E4 => ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ) (0 : E4 →L[ℝ] ℂ) 0 := hasFDerivAt_const _ _
    have e' : (⇑((innerSL ℂ (T.Ω : T.H)).restrictScalars ℝ) ∘ fun x => T.U.trans x (v : T.H)) =
        fun _ : E4 => ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ := funext c
    rw [e'] at k
    exact congrArg (fun L : E4 →L[ℝ] ℂ => L e) (k.unique z)

/-- Every direction is a unitary rotation of `e₁`. -/
theorem turn {w : E4} (hw : ‖w‖ = 1) : ∃ g : SL2 × SL2, g.1.1 ∈ unitary M2 ∧ g.2.1 ∈ unitary M2 ∧
    ∀ c : ℝ, euc (c • w) = g.1.1 * euc (c • e₁) * g.2.1ᵀ := by
  refine ⟨(Pole.A w hw * (Pole.A e₁ e₁_norm)⁻¹, 1), ?_, one_mem _, fun c => ?_⟩
  · exact mul_mem (Pole.A_unitary w hw) (inv_unitary (Pole.A_unitary _ _))
  · have k : (Pole.A e₁ e₁_norm)⁻¹.1 * euc e₁ = 1 :=
      congrArg Subtype.val (inv_mul_cancel (Pole.A e₁ e₁_norm))
    rw [Pole.euc_smul, Pole.euc_smul, Matrix.SpecialLinearGroup.coe_mul]
    simp only [Matrix.SpecialLinearGroup.coe_one, transpose_one, mul_one, Matrix.mul_smul]
    rw [Matrix.mul_assoc, k, mul_one]; rfl

theorem rot_inv (g : SL2 × SL2) (X : T.L) : T.rot g (T.rot g⁻¹ X) = X := by
  rw [← Module.End.mul_apply, ← map_mul]; simp
theorem inv_rot (g : SL2 × SL2) (X : T.L) : T.rot g⁻¹ (T.rot g X) = X := by
  rw [← Module.End.mul_apply, ← map_mul]; simp

theorem at_cov (h : Core T) {n m : ℕ} (S : T.ShortDistance n m) {w : E4} {g : SL2 × SL2} (h1 : g.1.1 ∈ unitary M2)
    (h2 : g.2.1 ∈ unitary M2) (hg : ∀ c : ℝ, euc (c • w) = g.1.1 * euc (c • e₁) * g.2.1ᵀ) {V W : T.L}
    (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) (s : ℝ) :
    S.cAt V W s w = S.cAt (T.rot g⁻¹ V) (T.rot g⁻¹ W) s e₁ ∧
      S.dAt V W s w = T.rot g (S.dAt (T.rot g⁻¹ V) (T.rot g⁻¹ W) s e₁) := by
  have k := S.covariant g.1 g.2 h1 h2 ((s / 2) • e₁) (-((s / 2) • e₁)) ((s / 2) • w) (-((s / 2) • w)) (hg _)
    (by rw [← neg_smul, ← neg_smul]; exact hg _) _ (h.rot_dim g⁻¹ n V hV) _ (h.rot_dim g⁻¹ m W hW)
  rwa [show ((g.1, g.2) : SL2 × SL2) = g from rfl, rot_inv, rot_inv] at k

end GoT.WardProof.Radial
