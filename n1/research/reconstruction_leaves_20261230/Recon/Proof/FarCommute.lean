import Recon.Stmt.Central

/-!
# `FarCommute`

`Fam T i F` says that `F x` is a local operator of parity `i`, shifted by `x`. The families are built from the constants and the smeared fields by
sums and products, so covariance and graded commutation at large spacelike distance are inductions. `G i` consists of the values `F 0`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace Recon.Cen.Far

variable {T : Theory}

/-- The sign of the exchange of two operators of parity `i` and `j`. -/
def sg (i j : Fin 2) : ℂ := if i = 1 ∧ j = 1 then -1 else 1

theorem sg_add_left (i i' j : Fin 2) : sg (i + i') j = sg i j * sg i' j := by
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> simp [sg]

theorem sg_add_right (i j j' : Fin 2) : sg i (j + j') = sg i j * sg i j' := by
  fin_cases i <;> fin_cases j <;> fin_cases j' <;> simp [sg]

/-- Local operators of parity `i` together with their translates. -/
inductive Fam (T : Theory) : Fin 2 → (E4 → Module.End ℂ T.U.smooth) → Prop
  | zero (i) : Fam T i fun _ => 0
  | const (c : ℂ) : Fam T 0 fun _ => algebraMap ℂ _ c
  | gen (i) (V : T.L) (h : Test) : T.par V = sg i 1 • V → HasCompactSupport h → Fam T i fun x => T.field V (h.compSubConstCLM ℂ x)
  | add {i F G} : Fam T i F → Fam T i G → Fam T i fun x => F x + G x
  | mul {i j F G} : Fam T i F → Fam T j G → Fam T (i + j) fun x => F x * G x

theorem shift_zero (h : Test) : h.compSubConstCLM ℂ (0 : E4) = h := by ext x; simp

theorem Fam.mem {i F} (h : Fam T i F) : F 0 ∈ Alg T := by
  induction h with
  | zero => exact zero_mem _
  | const c => exact Subalgebra.algebraMap_mem _ c
  | gen i V h _ c => exact Algebra.subset_adjoin ⟨V, h, c, by simp only [shift_zero]⟩
  | add _ _ a b => exact add_mem a b
  | mul _ _ a b => exact mul_mem a b

/-- Translation of a vector in the smooth domain. -/
def tr (x : E4) (v : T.U.smooth) : T.U.smooth := ⟨T.U.trans x v, PoincareRep.trans_mem v.2 x⟩

theorem Fam.cov (hF : Fields T) {i F} (h : Fam T i F) (x : E4) : ∀ v, tr x (F 0 v) = F x (tr x v) := by
  induction h with
  | zero => intro v; ext; simp [tr]
  | const c => intro v; ext; simp [tr, Module.algebraMap_end_apply]
  | gen i V h _ _ =>
    intro v; ext
    simp only [shift_zero]
    exact hF.field_trans V x h _ (fun z => by simp) v
  | add _ _ a b =>
    intro v
    rw [LinearMap.add_apply, LinearMap.add_apply, ← a, ← b]
    ext; simp [tr]
  | mul _ _ a b => intro v; rw [Module.End.mul_apply, Module.End.mul_apply, a, b]

theorem spacelike_symm {f g : Test} (h : Spacelike f g) : Spacelike g f := fun x hx y hy => by
  have := h y hy x hx
  simp only [spaceSq, PiLp.sub_apply] at this ⊢
  calc _ = (y 0 - x 0) ^ 2 := by ring
    _ < _ := this
    _ = _ := Finset.sum_congr rfl fun _ _ => by ring

theorem exists_radius {h : Test} (c : HasCompactSupport h) : ∃ ρ : ℝ, ∀ x ∈ tsupport h, ∀ μ, |x μ| ≤ ρ := by
  obtain ⟨ρ, hρ⟩ := c.isCompact.isBounded.exists_norm_le
  exact ⟨ρ, fun x hx μ => (PiLp.norm_apply_le x μ).trans (hρ x hx)⟩

/-- The box is far away in the direction `1`. -/
theorem far {f g : Test} (cf : HasCompactSupport f) (cg : HasCompactSupport g) :
    ∀ᶠ R : ℝ in atTop, ∀ y ∈ farBox, Spacelike f (g.compSubConstCLM ℂ (R • y)) := by
  obtain ⟨r, hr⟩ := exists_radius cf
  obtain ⟨s, hs⟩ := exists_radius cg
  filter_upwards [eventually_gt_atTop (r + s), eventually_gt_atTop 0] with R h1 h0 y hy a ha b hb
  have hc : b - R • y ∈ tsupport g := by
    refine map_mem_closure (f := fun z : E4 => z - R • y) (by fun_prop) hb fun z hz => ?_
    simpa using hz
  obtain ⟨y0, y0', y1, -⟩ := hy
  have a0 := abs_le.1 (hr a ha 0)
  have a1 := abs_le.1 (hr a ha 1)
  have c0 := abs_le.1 (hs _ hc 0)
  have c1 := abs_le.1 (hs _ hc 1)
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at c0 c1
  have m0 : 0 ≤ R * y 0 := by positivity
  have m0' : R * y 0 ≤ R := by nlinarith
  have m1 : R * 3 ≤ R * y 1 := by nlinarith
  have k : (a 0 - b 0) ^ 2 < (a 1 - b 1) ^ 2 := by
    refine sq_lt_sq.2 (lt_of_lt_of_le (b := b 1 - a 1) (abs_lt.2 ⟨?_, ?_⟩) ?_)
    · linarith
    · linarith
    · rw [abs_sub_comm]; exact le_abs_self _
  refine k.trans_le ?_
  simp only [spaceSq, Fin.sum_univ_three, PiLp.sub_apply]
  have : (Fin.succ 0 : Fin 4) = 1 := rfl
  rw [this]
  nlinarith [sq_nonneg (a (Fin.succ 1) - b (Fin.succ 1)), sq_nonneg (a (Fin.succ 2) - b (Fin.succ 2))]

theorem fields_comm (hL : Locality T) (i j : Fin 2) {V W : T.L} (hV : T.par V = sg i 1 • V) (hW : T.par W = sg j 1 • W) {f g : Test}
    (h : Spacelike f g) : T.field V f * T.field W g = sg i j • (T.field W g * T.field V f) := by
  have two (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases two i with rfl | rfl
  · rw [hL.local_even V W (by simpa [sg] using hV) f g h]; simp [sg]
  rcases two j with rfl | rfl
  · rw [← hL.local_even W V (by simpa [sg] using hW) g f (spacelike_symm h)]; simp [sg]
  · rw [hL.local_odd V W (by simpa [sg] using hV) (by simpa [sg] using hW) f g h]
    ext v; simp [sg]

theorem Fam.comm (hL : Locality T) {i j F G} (hF : Fam T i F) (hG : Fam T j G) :
    ∀ᶠ R : ℝ in atTop, ∀ y ∈ farBox, F 0 * G (R • y) = sg i j • (G (R • y) * F 0) := by
  induction hF with
  | zero => exact .of_forall fun R y _ => by simp
  | const c => exact .of_forall fun R y _ => by simp [sg, Algebra.commutes c]
  | add _ _ a b =>
    filter_upwards [a, b] with R a b y hy
    rw [add_mul, mul_add, smul_add, a y hy, b y hy]
  | mul _ _ a b =>
    filter_upwards [a, b] with R a b y hy
    rw [mul_assoc, b y hy, mul_smul_comm, ← mul_assoc, a y hy, smul_mul_assoc, smul_smul, sg_add_left, mul_comm (sg _ _), mul_assoc]
  | gen i V f hV cf =>
    simp only [shift_zero]
    induction hG with
    | zero => exact .of_forall fun R y _ => by simp
    | const c => exact .of_forall fun R y _ => by simp [sg, Algebra.commutes c]
    | gen j W g hW cg =>
      filter_upwards [far cf cg] with R h y hy
      exact fields_comm hL i j hV hW (h y hy)
    | add _ _ a b =>
      filter_upwards [a, b] with R a b y hy
      rw [add_mul, mul_add, smul_add, a y hy, b y hy]
    | mul _ _ a b =>
      filter_upwards [a, b] with R a b y hy
      rw [← mul_assoc, a y hy, smul_mul_assoc, mul_assoc, b y hy, mul_smul_comm, smul_smul, sg_add_right, mul_assoc]

/-- The values of the families. -/
def G (T : Theory) (i : Fin 2) : Set (Module.End ℂ T.U.smooth) := {A | ∃ F, Fam T i F ∧ F 0 = A}

theorem par_par (V : T.L) : T.par (T.par V) = V := by
  have : ((-1, -1) : SL2 × SL2) * (-1, -1) = 1 := by ext <;> simp
  rw [par, ← Module.End.mul_apply, ← map_mul, this, map_one, Module.End.one_apply]

theorem split {A} (hA : A ∈ Alg T) : ∃ a ∈ G T 0, ∃ b ∈ G T 1, A = a + b := by
  induction hA using Algebra.adjoin_induction with
  | mem A h =>
    obtain ⟨V, h, c, rfl⟩ := h
    refine ⟨_, ⟨_, .gen 0 ((1 / 2 : ℂ) • (V + T.par V)) h ?_ c, rfl⟩, _, ⟨_, .gen 1 ((1 / 2 : ℂ) • (V - T.par V)) h ?_ c, rfl⟩, ?_⟩
    · rw [map_smul, map_add, par_par]; simp [sg, add_comm]
    · rw [map_smul, map_sub, par_par]; simp [sg, ← smul_neg]
    · simp only [shift_zero]
      rw [← LinearMap.add_apply, ← map_add]
      congr 2
      module
  | algebraMap c => exact ⟨_, ⟨_, .const c, rfl⟩, _, ⟨_, .zero 1, rfl⟩, by simp⟩
  | add A B _ _ a b =>
    obtain ⟨_, ⟨F, hF, rfl⟩, _, ⟨F', hF', rfl⟩, rfl⟩ := a
    obtain ⟨_, ⟨K, hK, rfl⟩, _, ⟨K', hK', rfl⟩, rfl⟩ := b
    exact ⟨_, ⟨_, hF.add hK, rfl⟩, _, ⟨_, hF'.add hK', rfl⟩, by abel⟩
  | mul A B _ _ a b =>
    obtain ⟨_, ⟨F, hF, rfl⟩, _, ⟨F', hF', rfl⟩, rfl⟩ := a
    obtain ⟨_, ⟨K, hK, rfl⟩, _, ⟨K', hK', rfl⟩, rfl⟩ := b
    exact ⟨_, ⟨_, (hF.mul hK).add (hF'.mul hK'), rfl⟩, _, ⟨_, (hF.mul hK').add (hF'.mul hK), rfl⟩, by noncomm_ring⟩

theorem _root_.Recon.Cen.farCommute : FarCommute := by
  intro T hF hL
  refine ⟨G T, ?_, fun A hA => split hA, ?_⟩
  · rintro i _ ⟨F, h, rfl⟩; exact h.mem
  rintro i j _ ⟨F, hA, rfl⟩ _ ⟨K, hB, rfl⟩
  filter_upwards [hA.comm hL hB] with R h y hy v w hv hw
  have e1 : tr (R • y) (K 0 v) = K (R • y) v := by
    rw [hB.cov hF]; congr 1; exact Subtype.ext (hv _)
  have e2 : tr (R • y) (K 0 (tr (-(R • y)) (F 0 v))) = K (R • y) (F 0 v) := by
    rw [hB.cov hF]; congr 1; ext
    change T.U.trans _ (T.U.trans _ _) = _
    have z (u : T.H) : T.U.trans 0 u = u := (T.U.trans 0).injective (by rw [← T.U.trans_add, add_zero])
    rw [← T.U.trans_add, add_neg_cancel, z]
  have e3 (u : T.U.smooth) : ⟪(w : T.H), (tr (R • y) u : T.H)⟫_ℂ = ⟪(w : T.H), (u : T.H)⟫_ℂ := by
    conv_lhs => rw [← hw (R • y)]
    exact (T.U.trans (R • y)).inner_map_map _ _
  change ⟪(w : T.H), (F 0 (tr (R • y) (K 0 v)) : T.H)⟫_ℂ = sg i j * ⟪(w : T.H), (K 0 (tr (-(R • y)) (F 0 v)) : T.H)⟫_ℂ
  rw [← e3 (K 0 _), e2, e1, ← Module.End.mul_apply, h y hy, ← inner_smul_right]
  rfl

example : FarCommute := farCommute

end Recon.Cen.Far
