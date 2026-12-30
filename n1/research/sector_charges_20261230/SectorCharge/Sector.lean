import SectorCharge.Almost
import SectorCharge.Bounded

/-! # The charges of one sector

The relations on the words of a `Family` give the charges on all smooth vectors.
1. By the algebra `‖Q_α Y‖² + ‖Q̄_α Y‖² = a Σ_μ σ^μ_αα ⟨Y, P_μ Y⟩` on words. The words `(1 + P_0)^k Y` are in the family, and `1 + P_0` commutes with the charges
   on words. So all energy norms of `Q_α Y` are bounded (`charge_bound`), and `Q_α` extends to the smooth vectors.
2. The relations are equations between operators with energy bounds. So they hold everywhere. In the variation of a field both sides are continuous in the test
   function and linear in the label. In the covariance both sides are continuous in the Lorentz map, after a scalar product with a word. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace Topology
open Filter Complex GoT GoT.Theory LatticeGap LatticeDag.Sectors

namespace SectorCharge

variable {T : Theory} {F : Sector T} {G : Family T} {R : Set SL2}

/-- The combinations of words of the family. -/
def Family.S (G : Family T) : Submodule ℂ (Combo T) := Submodule.span ℂ G.A

theorem Family.map (G : Family T) {f : Combo T →ₗ[ℂ] Combo T} (h : ∀ X ∈ G.A, f X ∈ G.A) {X : Combo T} (hX : X ∈ G.S) : f X ∈ G.S := by
  have : G.S ≤ G.S.comap f := Submodule.span_le.mpr fun X hX => Submodule.subset_span (h X hX)
  exact this hX

/-- A linear relation on the words of the family holds on their combinations. -/
theorem Family.lin (G : Family T) {M : Type*} [AddCommGroup M] [Module ℂ M] {f g : Combo T →ₗ[ℂ] M} (h : ∀ X ∈ G.A, f X = g X) {X : Combo T}
    (hX : X ∈ G.S) : f X = g X := by
  have : G.S ≤ LinearMap.eqLocus f g := Submodule.span_le.mpr h
  exact this hX

theorem Family.de (G : Family T) (k : ℕ) {X : Combo T} (hX : X ∈ G.S) : de^[k] X ∈ G.S := by
  induction k with
  | zero => exact hX
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact add_mem ih (G.map (G.dp 0) ih)

/-- A map on words with energy bounds extends. -/
theorem exists_op {S : Submodule ℂ (Combo T)} (sp : F.U.SpectrumIn forwardCone)
    (d : ∀ (u : F.U.smooth) (k : ℕ), ∀ s > 0, ∃ X ∈ S, ‖(F.U.energy k (u - vec F X) : F.H)‖ < s) (D : Combo T →ₗ[ℂ] Combo T)
    (h : ∀ k, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ X ∈ S, ‖(F.U.energy k (vec F (D X)) : F.H)‖ ≤ C * ‖(F.U.energy N (vec F X) : F.H)‖) :
    ∃ q : Module.End ℂ F.U.smooth, Bdd q ∧ ∀ X ∈ S, q (vec F X) = vec F (D X) := by
  choose C N C0 h using h
  have b : ∀ (k : ℕ) (X : S), ‖(F.U.energy k ((vec F ∘ₗ D).domRestrict S X) : F.H)‖ ≤ C k * ‖(F.U.energy (N k) ((vec F).domRestrict S X) : F.H)‖ :=
    fun k X => h k X.1 X.2
  have e : ∀ (u : F.U.smooth) (k : ℕ), ∀ s > 0, ∃ X : S, ‖(F.U.energy k (u - (vec F).domRestrict S X) : F.H)‖ < s := fun u k s s0 => by
    obtain ⟨X, hX, h⟩ := d u k s s0
    exact ⟨⟨X, hX⟩, h⟩
  have x := extend (E := S) sp C0 b e
  obtain ⟨q, h1, b1⟩ := x
  refine ⟨q, ?_, ?_⟩
  · intro k
    exact ⟨C k, N k, C0 k, b1 k⟩
  · intro X hX
    exact h1 ⟨X, hX⟩

section rules
variable (r : Rules F G R)
include r

theorem Rules.star' (α) {X Y : Combo T} (hX : X ∈ G.S) (hY : Y ∈ G.S) :
    ⟪(vec F Y : F.H), (vec F (db α X) : F.H)⟫_ℂ = -⟪(vec F (dc α Y) : F.H), (vec F X : F.H)⟫_ℂ := by
  have a (Y) (hY : Y ∈ G.A) : ⟪(vec F Y : F.H), (vec F (db α X) : F.H)⟫_ℂ = -⟪(vec F (dc α Y) : F.H), (vec F X : F.H)⟫_ℂ := by
    induction hX using Submodule.span_induction with
    | mem X hX => exact r.star α X hX Y hY
    | zero => simp
    | add X X' _ _ a b => simp only [map_add, Submodule.coe_add, inner_add_right, a, b, neg_add]
    | smul c X _ a => simp only [map_smul, Submodule.coe_smul, inner_smul_right, a, mul_neg]
  induction hY using Submodule.span_induction with
  | mem Y hY => exact a Y hY
  | zero => simp
  | add X X' _ _ a b => simp only [map_add, Submodule.coe_add, inner_add_left, a, b, neg_add]
  | smul c X _ a => simp only [map_smul, Submodule.coe_smul, inner_smul_left, a, mul_neg]

theorem Rules.mixed' (hF : Fields F.theory) (α β) {X : Combo T} (hX : X ∈ G.S) :
    vec F (dc α (db β X)) + vec F (db β (dc α X)) = -(T.a : ℂ) • ∑ μ, pauli μ α β • F.U.P μ (vec F X) := by
  have := G.lin (f := vec F ∘ₗ (dc α ∘ₗ db β + db β ∘ₗ dc α + (T.a : ℂ) • ∑ μ, pauli μ α β • dp μ)) (g := 0)
    (fun X hX => by simpa using r.mixed α β X hX) hX
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_add, map_smul, map_sum, LinearMap.zero_apply,
    dp_vec hF] at this
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left this

theorem Rules.anti' (α β) {X : Combo T} (hX : X ∈ G.S) : vec F (dc α (dc β X)) + vec F (dc β (dc α X)) = 0 := by
  have := G.lin (f := vec F ∘ₗ (dc α ∘ₗ dc β + dc β ∘ₗ dc α)) (g := 0) (fun X hX => by simpa using r.anti α β X hX) hX
  simpa using this

/-- The algebra bounds the charges by the energy. -/
theorem Rules.sq_sum (hF : Fields F.theory) (α) {Y : Combo T} (hY : Y ∈ G.S) :
    (((‖(vec F (dc α Y) : F.H)‖ ^ 2 + ‖(vec F (db α Y) : F.H)‖ ^ 2 : ℝ)) : ℂ) =
      (T.a : ℂ) * ∑ μ, pauli μ α α * ⟪(vec F Y : F.H), (F.U.P μ (vec F Y) : F.H)⟫_ℂ := by
  have hd := G.map (G.dc α) hY
  have hb := G.map (G.db α) hY
  have s1 := r.star' α hd hY
  have s2 := r.star' α hY hb
  have n (v : F.H) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have s2' : ⟪(vec F Y : F.H), (vec F (dc α (db α Y)) : F.H)⟫_ℂ = -⟪(vec F (db α Y) : F.H), (vec F (db α Y) : F.H)⟫_ℂ := by
    rw [s2, neg_neg, ← inner_conj_symm, ← neg_neg ⟪(vec F (dc α (db α Y)) : F.H), (vec F Y : F.H)⟫_ℂ, ← s2, map_neg, n, conj_ofReal, ← n, s2]
  have m := congrArg (fun v : F.U.smooth => ⟪(vec F Y : F.H), (v : F.H)⟫_ℂ) (r.mixed' hF α α hY)
  simp only [Submodule.coe_add, inner_add_right, Submodule.coe_smul, Submodule.coe_sum, inner_smul_right, inner_sum] at m
  rw [s1, s2', n, n] at m
  push_cast at m ⊢
  linear_combination -m

theorem Rules.bound0 (hF : Fields F.theory) (sp : F.U.SpectrumIn forwardCone) (α) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ Y ∈ G.S,
    ‖(vec F (dc α Y) : F.H)‖ ≤ C * ‖(F.U.energy N (vec F Y) : F.H)‖ ∧ ‖(vec F (db α Y) : F.H)‖ ≤ C * ‖(F.U.energy N (vec F Y) : F.H)‖ := by
  obtain ⟨C, N, C0, h⟩ := ((Bdd.sum sp Finset.univ fun μ => (bdd_P sp μ).smul (pauli μ α α)).smul (T.a : ℂ)) 0
  refine ⟨C + 1, N, by positivity, fun Y hY => ?_⟩
  have h := h (vec F Y)
  rw [Point.energy_zero] at h
  have m := LimitForm.energy_mono sp (Nat.zero_le N) (vec F Y)
  rw [Point.energy_zero] at m
  have e : (T.a : ℂ) * ∑ μ, pauli μ α α * ⟪(vec F Y : F.H), (F.U.P μ (vec F Y) : F.H)⟫_ℂ =
      ⟪(vec F Y : F.H), (((T.a : ℂ) • ∑ μ, pauli μ α α • F.U.P μ) (vec F Y) : F.H)⟫_ℂ := by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, Submodule.coe_smul, Submodule.coe_sum, inner_smul_right, inner_sum]
  have q := congrArg norm (r.sq_sum hF α hY)
  rw [e, norm_real, Real.norm_of_nonneg (by positivity)] at q
  have q := q.trans_le (norm_inner_le_norm _ _)
  set y := ‖(vec F Y : F.H)‖
  set z := ‖(F.U.energy N (vec F Y) : F.H)‖
  have y0 : 0 ≤ y := norm_nonneg _
  have z0 : 0 ≤ z := norm_nonneg _
  have b : y * ‖((((T.a : ℂ) • ∑ μ, pauli μ α α • F.U.P μ) (vec F Y) : F.U.smooth) : F.H)‖ ≤ ((C + 1) * z) ^ 2 := by
    calc _ ≤ z * (C * z) := mul_le_mul m h (norm_nonneg _) z0
      _ ≤ _ := by nlinarith [mul_nonneg C0 (sq_nonneg z), sq_nonneg z, mul_nonneg (mul_nonneg C0 C0) (sq_nonneg z)]
  have q := q.trans b
  exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖(vec F (db α Y) : F.H)‖]) (by positivity) |>.2,
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖(vec F (dc α Y) : F.H)‖]) (by positivity) |>.2⟩

omit r in
theorem energy_add (N k : ℕ) (v : F.U.smooth) : F.U.energy N (F.U.energy k v) = F.U.energy (N + k) v := by
  change ((1 + F.U.P 0) ^ N * (1 + F.U.P 0) ^ k) v = _
  rw [← pow_add]; rfl

theorem Rules.charge_bound (hF : Fields F.theory) (sp : F.U.SpectrumIn forwardCone) (α) (k : ℕ) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ X ∈ G.S,
    ‖(F.U.energy k (vec F (dc α X)) : F.H)‖ ≤ C * ‖(F.U.energy N (vec F X) : F.H)‖ ∧
    ‖(F.U.energy k (vec F (db α X)) : F.H)‖ ≤ C * ‖(F.U.energy N (vec F X) : F.H)‖ := by
  obtain ⟨C, N, C0, h⟩ := r.bound0 hF sp α
  refine ⟨C, N + k, C0, fun X hX => ?_⟩
  have := h _ (G.de k hX)
  rw [dc, db, ← de_der, ← de_der, de_vec hF, de_vec hF, de_vec hF, energy_add] at this
  exact this

/-- The vectors of the family. -/
def Family.M (G : Family T) (F : Sector T) : Submodule ℂ F.U.smooth := G.S.map (vec F)

omit r in
theorem Family.denseM (G : Family T) (hF : Fields F.theory) (u : F.U.smooth) (k : ℕ) (s : ℝ) (s0 : s > 0) :
    ∃ x ∈ G.M F, ‖(F.U.energy k (u - x) : F.H)‖ < s := by
  obtain ⟨X, hX, h⟩ := G.dense F hF u k s s0
  exact ⟨_, ⟨X, hX, rfl⟩, h⟩

theorem Rules.exists_charge (hF : Fields F.theory) (sp : F.U.SpectrumIn forwardCone) (α) :
    (∃ q : Module.End ℂ F.U.smooth, Bdd q ∧ ∀ X ∈ G.S, q (vec F X) = vec F (dc α X)) ∧
    ∃ q : Module.End ℂ F.U.smooth, Bdd q ∧ ∀ X ∈ G.S, q (vec F X) = vec F (db α X) := by
  refine ⟨exists_op sp (G.dense F hF) (dc α) fun k => ?_, exists_op sp (G.dense F hF) (db α) fun k => ?_⟩
  · obtain ⟨C, N, C0, h⟩ := r.charge_bound hF sp α k
    exact ⟨C, N, C0, fun X hX => (h X hX).1⟩
  · obtain ⟨C, N, C0, h⟩ := r.charge_bound hF sp α k
    exact ⟨C, N, C0, fun X hX => (h X hX).2⟩

end rules

theorem bdd_one : Bdd (1 : Module.End ℂ F.U.smooth) := fun k => ⟨1, k, zero_le_one, fun v => by simp⟩

/-- A relation between two scalar products with operators, on the right. -/
theorem form_zero (hF : Fields F.theory) (G : Family T) (sp : F.U.SpectrumIn forwardCone) {A A' : Module.End ℂ F.U.smooth} (a : Bdd A) (a' : Bdd A')
    (x y : F.H) (h : ∀ u ∈ G.M F, ⟪x, (A u : F.H)⟫_ℂ + ⟪y, (A' u : F.H)⟫_ℂ = 0) (u : F.U.smooth) :
    ⟪x, (A u : F.H)⟫_ℂ + ⟪y, (A' u : F.H)⟫_ℂ = 0 := by
  obtain ⟨C, N, C0, b⟩ := a 0
  obtain ⟨D, M, D0, b'⟩ := a' 0
  simp only [Point.energy_zero] at b b'
  refine zero_on (G.denseM hF) (N := max N M) (C := ‖x‖ * C + ‖y‖ * D)
    ((innerSL ℂ x).toLinearMap ∘ₗ F.U.smooth.subtype ∘ₗ A + (innerSL ℂ y).toLinearMap ∘ₗ F.U.smooth.subtype ∘ₗ A') (by positivity) (fun v => ?_) h u
  change ‖⟪x, (A v : F.H)⟫_ℂ + ⟪y, (A' v : F.H)⟫_ℂ‖ ≤ _
  have m1 := (b v).trans (mul_le_mul_of_nonneg_left (LimitForm.energy_mono sp (le_max_left N M) v) C0)
  have m2 := (b' v).trans (mul_le_mul_of_nonneg_left (LimitForm.energy_mono sp (le_max_right N M) v) D0)
  refine (norm_add_le _ _).trans ?_
  rw [add_mul, mul_assoc, mul_assoc]
  exact add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left m1 (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left m2 (norm_nonneg _)))

/-- The variation of all fields. -/
theorem variation (hF : Fields F.theory) (sp : F.U.SpectrumIn forwardCone) (G : Family T) {q : Module.End ℂ F.U.smooth} (bq : Bdd q)
    {φ : Module.End ℂ T.L} (hq : ∀ X ∈ G.S, q (vec F X) = vec F (der φ T.par LinearMap.id X)) (V : T.L) (h : Test) :
    q * F.field V h - F.field (T.par V) h * q = F.field (φ V) h := by
  have one (b) (hb : b ∈ G.B) (f) (hf : f ∈ G.t) : q * F.field b f - F.field (T.par b) f * q - F.field (φ b) f = 0 := by
    refine Bdd.zero (G.denseM hF) (((bq.mul (bdd_field hF b f)).sub sp ((bdd_field hF (T.par b) f).mul bq)).sub sp (bdd_field hF (φ b) f)) ?_
    rintro _ ⟨X, hX, rfl⟩
    have a := hq _ (G.map (G.op b hb f hf) hX)
    rw [der_op, map_add, vec_op, vec_op, vec_op, ← hq X hX] at a
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    rw [a, LinearMap.id_apply]; abel
  have two (b) (hb : b ∈ G.B) (h : Test) : q * F.field b h - F.field (T.par b) h * q = F.field (φ b) h := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    have c1 := bq.cont (fun k => field_cont hF b k v) 0
    have c2 := field_cont hF (T.par b) 0 (q v)
    have c3 := field_cont hF (φ b) 0 v
    simp only [Point.energy_zero] at c1 c2 c3
    have cl : IsClosed {h : Test | (q (F.field b h v) : F.H) - F.field (T.par b) h (q v) = F.field (φ b) h v} := isClosed_eq (c1.sub c2) c3
    have sub : G.t ⊆ {h : Test | (q (F.field b h v) : F.H) - F.field (T.par b) h (q v) = F.field (φ b) h v} := fun f hf =>
      congrArg Subtype.val (LinearMap.congr_fun (sub_eq_zero.mp (one b hb f hf)) v)
    exact closure_minimal sub cl (G.dense_test h)
  have : V ∈ Submodule.span ℂ G.B := G.span ▸ Submodule.mem_top
  induction this using Submodule.span_induction with
  | mem b hb => exact two b hb h
  | zero => simp
  | add V W _ _ a b =>
    simp only [map_add, LinearMap.add_apply, mul_add, add_mul]
    rw [add_sub_add_comm, a, b]
  | smul c V _ a =>
    simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_mul_assoc]
    rw [← smul_sub c, a]

theorem lor_inner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : PoincareRep H) (A : SL2) (v w : H) :
    ⟪U.lor A⁻¹ v, w⟫_ℂ = ⟪v, U.lor A w⟫_ℂ := by
  have : U.lor A (U.lor A⁻¹ v) = v := by simp
  rw [← (U.lor A).inner_map_map, this]

/-- **The charges of one sector.** -/
theorem chargeLaws (hF : Fields F.theory) (hr : Relativity F.theory) (r : Rules F G R) (dR : Dense R) :
    ∃ q qb : Fin 2 → Module.End ℂ F.U.smooth, ChargeLaws (recharge F q qb).theory := by
  have sp := hr.spectrum
  choose q bq hq using fun α => (r.exists_charge hF sp α).1
  choose qb bqb hqb using fun α => (r.exists_charge hF sp α).2
  have star (α) (v w : F.U.smooth) : ⟪(w : F.H), (qb α v : F.H)⟫_ℂ = -⟪(q α w : F.H), (v : F.H)⟫_ℂ := by
    have one (w) (hw : w ∈ G.M F) (v : F.U.smooth) : ⟪(w : F.H), (qb α v : F.H)⟫_ℂ + ⟪(q α w : F.H), (v : F.H)⟫_ℂ = 0 := by
      refine form_zero hF G sp (bqb α) bdd_one _ _ ?_ v
      rintro _ ⟨X, hX, rfl⟩
      obtain ⟨Y, hY, rfl⟩ := hw
      rw [hq α Y hY, hqb α X hX, r.star' α hX hY]
      exact neg_add_cancel _
    have two : ⟪(v : F.H), (q α w : F.H)⟫_ℂ + ⟪(qb α v : F.H), (w : F.H)⟫_ℂ = 0 := by
      refine form_zero hF G sp (bq α) bdd_one _ _ (fun w hw => ?_) w
      have := congrArg conj (one w hw v)
      rw [map_add, inner_conj_symm, inner_conj_symm, map_zero, add_comm] at this
      exact this
    have := congrArg conj two
    rw [map_add, inner_conj_symm, inner_conj_symm, map_zero, add_comm] at this
    exact eq_neg_of_add_eq_zero_left this
  have anti (α β) : q α * q β + q β * q α = 0 := by
    refine Bdd.zero (G.denseM hF) (((bq α).mul (bq β)).add sp ((bq β).mul (bq α))) ?_
    rintro _ ⟨X, hX, rfl⟩
    simp only [LinearMap.add_apply, Module.End.mul_apply]
    rw [hq β X hX, hq α X hX, hq α _ (G.map (G.dc β) hX), hq β _ (G.map (G.dc α) hX)]
    exact r.anti' α β hX
  have mixed (α β) : q α * qb β + qb β * q α = -(T.a : ℂ) • ∑ μ, pauli μ α β • F.U.P μ := by
    refine sub_eq_zero.mp (Bdd.zero (G.denseM hF) ((((bq α).mul (bqb β)).add sp ((bqb β).mul (bq α))).sub sp
      ((Bdd.sum sp Finset.univ fun μ => (bdd_P sp μ).smul (pauli μ α β)).smul (-(T.a : ℂ)))) ?_)
    rintro _ ⟨X, hX, rfl⟩
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply]
    rw [hqb β X hX, hq α X hX, hq α _ (G.map (G.db β) hX), hqb β _ (G.map (G.dc α) hX), r.mixed' hF α β hX]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    exact sub_self _
  have var (α) := variation hF sp G (bq α) (φ := T.δ α) (hq α)
  have varb (α) := variation hF sp G (bqb α) (φ := T.δb α) (hqb α)
  have one : one T ∈ G.S := Submodule.subset_span G.one
  have vac (α) : q α F.Ω = 0 := by
    have := hq α _ one
    rwa [dc, der_one, map_zero, show vec F (SectorCharge.one T) = F.Ω from vecAt_one F F.Ω] at this
  -- the charge on all words
  have all (α) (X : Combo T) : vec F (dc α X) = q α (vec F X) :=
    der_at (F := F) (vac α) (fun V h => sub_eq_iff_eq_add.mp (var α V h)) X
  have lor (A : SL2) (α) (v : F.U.smooth) : GoT.lo F.theory A (q α v) = ∑ β, (A⁻¹).1 α β • q β (GoT.lo F.theory A v) := by
    have base (A) (hA : A ∈ R) {X} (hX : X ∈ G.S) :
        GoT.lo F.theory A (q α (vec F X)) = ∑ β, (A⁻¹).1 α β • q β (GoT.lo F.theory A (vec F X)) := by
      have := G.lin (f := vec F ∘ₗ (turnC T A ∘ₗ dc α - ∑ β, (A⁻¹).1 α β • dc β ∘ₗ turnC T A)) (g := 0)
        (fun X hX => by
          have := r.lor A hA α X hX
          simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] using this) hX
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, map_sub, map_sum,
        map_smul, turnC_vec hr, all] at this
      exact sub_eq_zero.mp this
    have inv (β) : Continuous fun A : SL2 => (A⁻¹).1 α β := by
      have : ∀ A : SL2, (A⁻¹).1 = Matrix.adjugate A.1 := fun A => Matrix.SpecialLinearGroup.coe_inv A
      simp only [this]
      exact (continuous_subtype_val.matrix_adjugate).matrix_elem α β
    have move (w : F.U.smooth) (β) (u : F.U.smooth) : ⟪(qb β w : F.H), (u : F.H)⟫_ℂ = -⟪(w : F.H), (q β u : F.H)⟫_ℂ := by
      have := congrArg conj (star β w u)
      rwa [map_neg, inner_conj_symm, inner_conj_symm] at this
    have weak (w : F.U.smooth) (A) (v : F.U.smooth) : ⟪(w : F.H), F.U.lor A (q α v)⟫_ℂ +
        ∑ β, (A⁻¹).1 α β * ⟪(qb β w : F.H), F.U.lor A v⟫_ℂ = 0 := by
      have on (A) (hA : A ∈ R) : ⟪(w : F.H), F.U.lor A (q α v)⟫_ℂ + ∑ β, (A⁻¹).1 α β * ⟪(qb β w : F.H), F.U.lor A v⟫_ℂ = 0 := by
        have := form_zero hF G sp (bq α) bdd_one (F.U.lor A⁻¹ (w : F.H)) (F.U.lor A⁻¹ (∑ β, conj ((A⁻¹).1 α β) • (qb β w : F.H))) (fun u hu => by
          obtain ⟨X, hX, rfl⟩ := hu
          have e := congrArg (fun x : F.U.smooth => ⟪(w : F.H), (x : F.H)⟫_ℂ) (base A hA hX)
          simp only [Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right] at e
          rw [lor_inner, lor_inner, sum_inner]
          simp only [inner_smul_left, conj_conj, Module.End.one_apply]
          refine (congrArg₂ (· + ·) e (Finset.sum_congr rfl fun β _ => congrArg _ (move w β (GoT.lo F.theory A (vec F X))))).trans ?_
          simp only [mul_neg, Finset.sum_neg_distrib]
          exact add_neg_cancel _) v
        rw [lor_inner, lor_inner, sum_inner] at this
        simpa only [inner_smul_left, conj_conj, Module.End.one_apply] using this
      have c : Continuous fun A => ⟪(w : F.H), F.U.lor A (q α v)⟫_ℂ + ∑ β, (A⁻¹).1 α β * ⟪(qb β w : F.H), F.U.lor A v⟫_ℂ :=
        (continuous_const.inner (F.U.lor_continuous _)).add
          (continuous_finset_sum _ fun β _ => (inv β).mul (continuous_const.inner (F.U.lor_continuous _)))
      exact closure_minimal on (isClosed_eq c continuous_const) (dR A)
    refine sub_eq_zero.mp ?_
    set x := GoT.lo F.theory A (q α v) - ∑ β, (A⁻¹).1 α β • q β (GoT.lo F.theory A v) with hx
    have : ⟪(x : F.H), (x : F.H)⟫_ℂ = 0 := by
      have e := weak x A v
      have m : ∑ β, (A⁻¹).1 α β * ⟪(qb β x : F.H), F.U.lor A v⟫_ℂ = -∑ β, (A⁻¹).1 α β * ⟪(x : F.H), (q β (GoT.lo F.theory A v) : F.H)⟫_ℂ := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun β _ => (congrArg _ (move x β (GoT.lo F.theory A v))).trans (mul_neg _ _)
      rw [m] at e
      conv_lhs => rw [hx]
      rw [← hx, Submodule.coe_sub, inner_sub_right, Submodule.coe_sum, inner_sum]
      simp only [Submodule.coe_smul, inner_smul_right]
      exact e
    exact Subtype.ext (inner_self_eq_zero.mp this)
  exact ⟨q, qb, ⟨star, anti, mixed, fun A α v => by
    refine (congrArg Subtype.val (lor A α v)).trans ?_
    rw [Submodule.coe_sum]; rfl, fun α V h => ⟨var α V h, varb α V h⟩⟩⟩

end SectorCharge
