import Recon.Proof.CoreExtend

/-! # The node `StateField`

On the words the field is `op`. It is well defined because the clause `star` moves it to the other side of the scalar product, and `CoreExtend`
extends it to all smooth vectors. The energy bound for `k = 0` makes it continuous along approximating sequences,
so it is linear in the label and in the test function. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace Recon.StField

variable {T : Theory} {ν : Values T}

/-- The scalar product with one more field on the right. -/
theorem pair_op (V : T.L) (h : Test) (X Y : Combo T) :
    pair ν Y (op V h X) = X.sum fun l c => Y.sum fun l' c' => conj c' * c * ν (adj T l' ++ (V, h) :: l) := by
  rw [pair, op, Finsupp.lmapDomain_apply, Finsupp.sum_mapDomain_index]
  · simp
  · intro l a b
    simp only [Finsupp.sum, mul_add, add_mul, Finset.sum_add_distrib]

section
variable {K : List T.L → ℝ} {m : List T.L → Finset (ℕ × ℕ)} (reg : Regular T K m ν)
include reg

theorem pair_add_label (V V' h X Y) : pair ν Y (op (V + V') h X) = pair ν Y (op V h X) + pair ν Y (op V' h X) := by
  simp only [pair_op, reg.add_label, Finsupp.sum, mul_add, Finset.sum_add_distrib]

theorem pair_smul_label (a : ℂ) (V h X Y) : pair ν Y (op (a • V) h X) = a * pair ν Y (op V h X) := by
  simp only [pair_op, reg.smul_label, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pair_add_test (V h h' X Y) : pair ν Y (op V (h + h') X) = pair ν Y (op V h X) + pair ν Y (op V h' X) := by
  simp only [pair_op, reg.add_test, Finsupp.sum, mul_add, Finset.sum_add_distrib]

theorem pair_smul_test (a : ℂ) (V h X Y) : pair ν Y (op V (a • h) X) = a * pair ν Y (op V h X) := by
  simp only [pair_op, reg.smul_test, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U : PoincareRep H} {j : Combo T →ₗ[ℂ] U.smooth} (hj : IsSpace ν U j)
include hj

/-- Vectors are equal if their scalar products with all words are equal. -/
theorem ext_word {v w : U.smooth} (h : ∀ Y, ⟪(j Y : H), (v : H)⟫_ℂ = ⟪(j Y : H), (w : H)⟫_ℂ) : v = w := by
  have d : Dense (((LinearMap.range j).map U.smooth.subtype : Submodule ℂ H) : Set H) := hj.total
  refine Subtype.ext (sub_eq_zero.1 (d.eq_zero_of_inner_right (𝕜 := ℂ) ?_))
  rintro ⟨_, _, ⟨Y, rfl⟩, rfl⟩
  change ⟪(j Y : H), (v : H) - w⟫_ℂ = 0
  rw [inner_sub_right, h, sub_self]

theorem norm_word (X : Combo T) : ‖(j X : H)‖ ^ 2 = sq ν X := by
  rw [Recon.sq, ← hj.inner, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem energy_word (k : ℕ) (X : Combo T) : j (en k X) = U.energy k (j X) := by
  induction k generalizing X with
  | zero => simp [en, PoincareRep.energy]
  | succ k ih =>
    have e : en (k + 1) X = en k (X + mom 0 X) := by simp only [en, pow_succ]; rfl
    rw [e, ih, map_add, hj.mom, StCore.energy_succ, StCore.energy_one]

theorem norm_le {X Y : Combo T} {a : ℝ} (a0 : 0 ≤ a) (h : sq ν X ≤ a ^ 2 * sq ν Y) : ‖(j X : H)‖ ≤ a * ‖(j Y : H)‖ := by
  rw [← norm_word hj, ← norm_word hj, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

variable {N : T.L → ℕ} {c : T.L → ℕ → ℝ} {s : T.L → ℕ → Finset (ℕ × ℕ)} (st : State N c s ν)
include st

theorem op_zero (V : T.L) (h : Test) {X X' : Combo T} (e : j X = j X') : j (op V h X) = j (op V h X') :=
  ext_word hj fun Y => by rw [hj.inner, hj.inner, st.star, st.star, ← hj.inner, ← hj.inner, e]

/-- The field on the space of words. -/
theorem exists_word (V : T.L) (h : Test) : ∃ A : LinearMap.range j →ₗ[ℂ] U.smooth,
    ∀ (w : LinearMap.range j) X, (w : U.smooth) = j X → A w = j (op V h X) := by
  choose g hg using fun w : LinearMap.range j => w.2
  have k (w : LinearMap.range j) (X) (e : (w : U.smooth) = j X) : j (op V h (g w)) = j (op V h X) := op_zero hj st V h ((hg w).trans e)
  refine ⟨{ toFun := fun w => j (op V h (g w)), map_add' := fun v w => ?_, map_smul' := fun a w => ?_ }, k⟩
  · rw [k (v + w) (g v + g w) (by rw [map_add, hg, hg]; rfl), map_add, map_add]
  · rw [k (a • w) (a • g w) (by rw [map_smul, hg]; rfl), map_smul, map_smul]; rfl

variable [CompleteSpace H]

/-- One field operator, from `CoreExtend`. -/
theorem exists_field (c0 : ∀ V k, 0 ≤ c V k) (V : T.L) (h : Test) : ∃ B : Module.End ℂ U.smooth, (∀ X, B (j X) = j (op V h X)) ∧
    ∀ k w, ‖(U.energy k (B w) : H)‖ ≤ c V k * (s V k).sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(U.energy (k + N V) w : H)‖ := by
  obtain ⟨A, hA⟩ := exists_word hj st V h
  have pos (k) : 0 ≤ c V k * (s V k).sup (schwartzSeminormFamily ℂ E4 ℂ) h := mul_nonneg (c0 V k) (apply_nonneg _ _)
  suffices ∃ B : Module.End ℂ U.smooth, (∀ w : LinearMap.range j, B w = A w) ∧ _ from
    this.imp fun B hB => ⟨fun X => (hB.1 ⟨j X, X, rfl⟩).trans (hA _ X rfl), hB.2⟩
  refine coreExtend H U (LinearMap.range j) ?_ hj.total ?_ ?_ ?_ A (N V) (fun k => c V k * (s V k).sup (schwartzSeminormFamily ℂ E4 ℂ) h) ?_ pos ?_
  · rintro _ ⟨X, rfl⟩ y
    exact ⟨shift T y X, Subtype.ext (hj.trans y X)⟩
  · rintro μ _ ⟨X, rfl⟩
    exact ⟨mom μ X, hj.mom μ X⟩
  · rintro _ ⟨X, rfl⟩
    rw [← energy_word hj]
    simpa using norm_le hj zero_le_one (by simpa using st.mono X)
  · rintro μ _ ⟨X, rfl⟩
    rw [← energy_word hj, ← hj.mom]
    simpa using norm_le hj zero_le_one (by simpa using st.momentum μ X)
  · rintro ⟨_, X, rfl⟩
    rw [hA _ X rfl]
    exact ⟨_, rfl⟩
  · rintro k ⟨_, X, rfl⟩
    rw [hA _ X rfl, ← energy_word hj, ← energy_word hj]
    exact norm_le hj (pos k) (st.bound V k h X)

end Recon.StField

namespace Recon
open StField

/-- **The node `StateField`.** -/
theorem stateField : StateField := by
  intro T N c s ν c0 st H _ _ _ U j hj
  obtain ⟨K, m, reg⟩ := st.regular
  choose φ hw hb using exists_field hj st c0
  -- an identity of limits of values on words holds on all smooth vectors
  have lim (v : U.smooth) : ∃ u : ℕ → Combo T, ∀ V h, Tendsto (fun n => (φ V h (j (u n)) : H)) atTop (𝓝 (φ V h v)) := by
    have stable : LocalCore.Stable U (LinearMap.range j) := by
      rintro _ ⟨X, rfl⟩ y
      exact ⟨shift T y X, Subtype.ext (hj.trans y X)⟩
    obtain ⟨u, hu⟩ := StCore.approx U stable hj.total v
    choose X hX using fun n => (u n).2
    refine ⟨X, fun V h => tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
    have t := (hu (0 + N V)).const_mul (c V 0 * (s V 0).sup (schwartzSeminormFamily ℂ E4 ℂ) h)
    rw [mul_zero] at t
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) t
    have := hb V h 0 (v - u n)
    rwa [StCore.energy_zero, map_sub, Submodule.coe_sub, norm_sub_rev, show φ V h (u n : U.smooth) = φ V h (j (X n)) by rw [hX]] at this
  refine ⟨LinearMap.mk₂ ℂ φ (fun V V' h => ?_) (fun a V h => ?_) (fun V h h' => ?_) (fun a V h => ?_),
    fun V h X => hw V h X, fun V k h w => hb V h k w⟩ <;>
    refine LinearMap.ext fun v => Subtype.ext ?_ <;> obtain ⟨u, hu⟩ := lim v
  · refine tendsto_nhds_unique (hu _ _) (((hu V h).add (hu V' h)).congr fun n => ?_)
    rw [← Submodule.coe_add]
    refine congrArg _ (ext_word hj fun Y => ?_)
    simp only [hw, Submodule.coe_add, inner_add_right, hj.inner, pair_add_label reg]
  · refine tendsto_nhds_unique (hu _ _) (((hu V h).const_smul a).congr fun n => ?_)
    rw [← Submodule.coe_smul]
    refine congrArg _ (ext_word hj fun Y => ?_)
    simp only [hw, Submodule.coe_smul, inner_smul_right, hj.inner, pair_smul_label reg]
  · refine tendsto_nhds_unique (hu _ _) (((hu V h).add (hu V h')).congr fun n => ?_)
    rw [← Submodule.coe_add]
    refine congrArg _ (ext_word hj fun Y => ?_)
    simp only [hw, Submodule.coe_add, inner_add_right, hj.inner, pair_add_test reg]
  · refine tendsto_nhds_unique (hu _ _) (((hu V h).const_smul a).congr fun n => ?_)
    rw [← Submodule.coe_smul]
    refine congrArg _ (ext_word hj fun Y => ?_)
    simp only [hw, Submodule.coe_smul, inner_smul_right, hj.inner, pair_smul_test reg]

example : StateField := stateField

end Recon
