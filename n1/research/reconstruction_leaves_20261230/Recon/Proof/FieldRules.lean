import Recon.Stmt.Fibres

/-! # The node `FieldRules`

On words each law is a clause of `State`. A smooth vector is a limit of words `j uₙ` with `φ V h (j uₙ) → φ V h v` for all `V`, `h`
(`approx`): density in all powers of the energy and the bound for `k = 0`. This gives the adjoint law and the derivative law. For the laws
of the group the moved field is paired with a word and goes to the other side, so that only `j uₙ → v` is needed there (`moved`). -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology GoT.LineDeriv
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace Recon.StRules

variable {T : Theory} {N : T.L → ℕ} {c : T.L → ℕ → ℝ} {s : T.L → ℕ → Finset (ℕ × ℕ)} {ν : Values T}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U : PoincareRep H} {j : Combo T →ₗ[ℂ] U.smooth}
  {φ : T.L →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ U.smooth}

/-- The range of the word map is dense in `H`. -/
theorem dense_range (hj : IsSpace ν U j) : DenseRange fun X => (j X : H) := by
  refine hj.total.mono ?_
  rintro _ ⟨_, ⟨X, rfl⟩, rfl⟩
  exact ⟨X, rfl⟩

/-- A vector is determined by its scalar products with words. -/
theorem ext_word (hj : IsSpace ν U j) {a b : H} (h : ∀ Y, ⟪(j Y : H), a⟫_ℂ = ⟪(j Y : H), b⟫_ℂ) : a = b :=
  ext_inner_left ℂ fun w => congrFun ((dense_range hj).equalizer (g := fun w => ⟪w, a⟫_ℂ) (h := fun w => ⟪w, b⟫_ℂ)
    (by fun_prop) (by fun_prop) (funext h)) w

/-- Words approximate a smooth vector, also after a field is applied. -/
theorem approx [CompleteSpace H] (hj : IsSpace ν U j) (hφ : IsField N c s U j φ) (v : U.smooth) : ∃ u : ℕ → Combo T,
    Tendsto (fun n => (j (u n) : H)) atTop (𝓝 v) ∧ ∀ V h, Tendsto (fun n => (φ V h (j (u n)) : H)) atTop (𝓝 (φ V h v)) := by
  have st : LocalCore.Stable U (LinearMap.range j) := by
    rintro _ ⟨X, rfl⟩ y
    exact ⟨shift T y X, Subtype.ext (hj.trans y X)⟩
  have b (n : ℕ) := LocalCore.joint U _ st hj.total (fun i : Fin (n + 1) => U.energy i)
    (fun _ => LocalCore.energy_mem U _) v (1 / ((n : ℝ) + 1)) (by positivity)
  choose w hw b using b
  choose u hu using hw
  have e (k : ℕ) : Tendsto (fun n => ‖(U.energy k (v - w n) : H)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (b n ⟨k, Nat.lt_succ_of_le hn⟩).le
  refine ⟨u, ?_, fun V h => ?_⟩
  · have := e 0
    simp only [PoincareRep.energy, pow_zero, Module.End.one_apply, Submodule.coe_sub] at this
    simp only [hu]
    exact tendsto_iff_norm_sub_tendsto_zero.2 (this.congr fun n => norm_sub_rev _ _)
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (mul_zero (c V 0 * (s V 0).sup (schwartzSeminormFamily ℂ E4 ℂ) h) ▸ (e (0 + N V)).const_mul _))
    have b := hφ.bound V 0 h (v - w n)
    rw [PoincareRep.energy, pow_zero, Module.End.one_apply, map_sub, Submodule.coe_sub, norm_sub_rev] at b
    rw [hu]
    exact b

/-- The adjoint law on all smooth vectors. -/
theorem star_law [CompleteSpace H] (st : State N c s ν) (hj : IsSpace ν U j) (hφ : IsField N c s U j φ)
    (V : T.L) (h : Test) (v w : U.smooth) :
    ⟪(w : H), (φ V h v : H)⟫_ℂ = ⟪(φ (T.star V) (Deriv.cj h) w : H), (v : H)⟫_ℂ := by
  obtain ⟨u, u1, u2⟩ := approx hj hφ v
  obtain ⟨u', u1', u2'⟩ := approx hj hφ w
  refine tendsto_nhds_unique (u1'.inner (u2 V h)) (((u2' (T.star V) (Deriv.cj h)).inner u1).congr fun n => ?_)
  rw [hφ.word, hφ.word, hj.inner, hj.inner]
  exact (st.star V h _ _).symm

/-- A law `G φ G⁻¹ = φ'` that holds on words holds on all smooth vectors. -/
theorem moved [CompleteSpace H] (st : State N c s ν) (hj : IsSpace ν U j) (hφ : IsField N c s U j φ)
    (G : H ≃ₗᵢ[ℂ] H) (hG : ∀ v ∈ U.smooth, G v ∈ U.smooth) {V V' : T.L} {h h' : Test} (g : Combo T → Combo T)
    (e : ∀ X, (j (g X) : H) = G (j X)) (o : ∀ X, g (op V h X) = op V' h' (g X)) (v : U.smooth) :
    G (φ V h v) = (φ V' h' ⟨G v, hG v v.2⟩ : H) := by
  obtain ⟨u, u1, u2⟩ := approx hj hφ v
  refine ext_word hj fun Y => ?_
  rw [star_law st hj hφ]
  refine tendsto_nhds_unique (tendsto_const_nhds.inner ((G.continuous.tendsto _).comp (u2 V h)))
    ((tendsto_const_nhds.inner ((G.continuous.tendsto _).comp u1)).congr fun n => ?_)
  simp only [Function.comp_apply]
  rw [← e, ← star_law st hj hφ, hφ.word, hφ.word, ← e, o]

theorem shift_op (y : E4) (V : T.L) (h : Test) (X : Combo T) : shift T y (op V h X) = op V (Deriv.tr y h) (shift T y X) := by
  simp only [shift, op, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]; rfl

theorem turn_op (A : SL2) (V : T.L) (h : Test) (X : Combo T) :
    turnC A (op V h X) = op (T.rot (A, Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A) V) (GoT.pb A h) (turnC A X) := by
  simp only [turnC, op, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]; rfl

end Recon.StRules

namespace Recon
open StRules

/-- **The node `FieldRules`.** -/
theorem fieldRules : FieldRules := by
  intro T N c s ν st H _ _ _ U j hj φ hφ
  refine ⟨fun V h v w => star_law st hj hφ V h v w, fun V μ h => LinearMap.ext fun v => Subtype.ext ?_,
    fun V y h v => ?_, fun V A h v => ?_⟩
  · obtain ⟨u, -, u2⟩ := approx hj hφ v
    refine tendsto_nhds_unique (u2 _ h) (((u2 V _).const_smul (if μ = 0 then -I else -1)).congr fun n => ?_)
    refine ext_word hj fun Y => ?_
    rw [inner_smul_right, hφ.word, hφ.word, hj.inner, hj.inner]
    exact (st.der V μ h _ _).symm
  · exact moved st hj hφ (U.trans y) (fun v hv => PoincareRep.trans_mem hv y) (shift T y) (hj.trans y) (shift_op y V h) v
  · exact moved st hj hφ (U.lor A) (fun v hv => PoincareRep.lor_mem hv A) (turnC A) (hj.lor A) (turn_op A V h) v

example : FieldRules := fieldRules

end Recon
