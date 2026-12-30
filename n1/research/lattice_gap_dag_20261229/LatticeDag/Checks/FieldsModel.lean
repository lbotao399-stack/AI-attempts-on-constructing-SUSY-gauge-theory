import LatticeDag.FieldNodes

/-! The Euclidean clauses of `FieldNodes` hold in a small nonzero model: the field of `V` is the number `ℓ V`.
For each label `W ≠ 0` there is such a model in which `W` is not null. So the clauses do not contradict each other and do not force
a label to vanish. -/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap Module LatticeDag.FieldNodes

namespace LatticeDag.FieldNodes.Model

variable (l : Label →ₗ[ℂ] ℂ) (W : Label)

def G : Points := fun k _ => (MultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compLinearMap fun _ => l
def S : Schwinger := fun _ V f => ∏ j, l (V j) * ∫ x, f j x

theorem G_apply (k) (x : Fin k → E4) (V : Fin k → Label) : G l k x V = ∏ j, l (V j) := by simp [G]

theorem val_eq (w : Wd) : val (S l) w = (w.map fun p => l p.1 * ∫ x, p.2 x).prod := by
  unfold val S
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

theorem val_append (w w' : Wd) : val (S l) (w ++ w') = val (S l) w * val (S l) w' := by simp [val_eq]

theorem flip_neg (x : E4) : flip x = fun μ => if μ = 0 then -x μ else x μ := by
  funext μ
  by_cases h : μ = 0
  · subst h; simp [flip, e0]; ring
  · simp [flip, e0, h]

def flipE : E4 ≃ₗᵢ[ℝ] E4 where
  toFun := flip
  invFun := flip
  map_add' x y := by ext μ; simp only [flip, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  map_smul' c x := by ext μ; simp only [flip, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv := flip_flip
  right_inv := flip_flip
  norm_map' x := by
    change ‖flip x‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    have := congrFun (flip_neg x) μ
    rw [this]; split_ifs <;> simp

theorem integral_flip (f g : Test) (h : ∀ x, g (flip x) = conj (f x)) : ∫ x, g x = conj (∫ x, f x) := by
  rw [← integral_conj, ← (LinearIsometryEquiv.measurePreserving flipE).integral_comp flipE.toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (Eventually.of_forall h)

/-- The operations: the adjoint is `V ↦ conj (ℓ V) W`, rotations are trivial, derivatives are zero. -/
def ops (hl : ∀ n, W ∉ Label.dim n → ∀ V ∈ Label.dim n, l V = 0) : Ops where
  star := { toFun := fun V => conj (l V) • W
            map_add' := fun V V' => by rw [map_add, map_add, add_smul]
            map_smul' := fun c V => by rw [map_smul, smul_eq_mul, map_mul, MulAction.mul_smul] }
  rot := 1
  der := 0
  star_dim n V hV := by
    by_cases h : W ∈ Label.dim n
    · exact Submodule.smul_mem _ _ h
    · change conj (l V) • W ∈ _
      rw [hl n h V hV, map_zero, zero_smul]; exact zero_mem _
  der_dim _ n V _ := zero_mem _
  rot_dim _ n V hV := hV
  rot_poly V m := ⟨MvPolynomial.C (m V), fun A B => by simp⟩

variable {l W} {hl : ∀ n, W ∉ Label.dim n → ∀ V ∈ Label.dim n, l V = 0}

theorem mem_null {V : Label} (h : l V = 0) : V ∈ null (G l) := fun k i V' x _ => by
  rw [G_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Function.update_self, h])

theorem null_mem {V : Label} (h : V ∈ null (G l)) : l V = 0 := by
  have := h 1 0 (fun _ => 0) (fun _ => 0) fun _ _ _ => Subsingleton.elim _ _
  rw [G_apply] at this
  simpa using this

theorem star_apply (hW : l W = 1) (V) : l ((ops l W hl).star V) = conj (l V) := by
  change l (conj (l V) • W) = _
  rw [map_smul, hW, smul_eq_mul, mul_one]

theorem val_reflected (hW : l W = 1) {w w' : Wd} (h : Reflected (ops l W hl) w w') : val (S l) w' = conj (val (S l) w) := by
  have e : val (S l) w' = val (S l) w'.reverse := by simp only [val_eq, List.map_reverse, List.prod_reverse]
  rw [e]
  unfold Reflected at h
  generalize w'.reverse = w'' at h
  clear e
  induction h with
  | nil => simp [val_eq]
  | cons a _ ih =>
    rw [val_eq] at ih ⊢
    simp only [val_eq] at ih ⊢
    simp only [List.map_cons, List.prod_cons, map_mul, ih]
    rw [a.1, star_apply hW, integral_flip _ _ a.2]

theorem val_moved {y : E4} {w w' : Wd} (h : Moved y w w') : val (S l) w' = val (S l) w := by
  unfold Moved at h
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [val_eq] at ih ⊢
    simp only [List.map_cons, List.prod_cons, ih]
    rw [a.1, ← integral_add_right_eq_self _ y]
    simp only [a.2]

theorem form_eq {n m : ℕ} (c : Fin n → ℂ) (d : Fin m → ℂ) (F' : Fin n → Wd) (K : Fin m → Wd) (u : Fin n → ℂ)
    (h : ∀ i, val (S l) (F' i) = conj (u i)) :
    form (S l) c d F' K = conj (∑ i, c i * u i) * ∑ j, d j * val (S l) (K j) := by
  unfold form
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [val_append, h, map_mul]; ring

theorem square (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, mul_conj, ofReal_re, normSq_eq_norm_sq]

theorem integral_bound : ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧
    ∀ h : Test, ‖∫ x, h x‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h := by
  let q : Seminorm ℂ Test := (normSeminorm ℂ ℂ).comp (SchwartzMap.integralCLM ℂ (volume : Measure E4)).toLinearMap
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E4 ℂ) q
    (show Continuous fun f : Test => ‖SchwartzMap.integralCLM ℂ (volume : Measure E4) f‖ from
      (SchwartzMap.integralCLM ℂ (volume : Measure E4)).continuous.norm)
  refine ⟨C, s, C.2, fun f => ?_⟩
  have := h f
  simpa [q, SchwartzMap.integralCLM_apply] using this

theorem clauses (hW : l W = 1) : Axioms (S l) (G l) (ops l W hl) where
  points :=
    { empty := fun V f => by simp [S]
      smooth := fun k V => by simp only [G_apply]; exact contDiffOn_const
      kernel := fun k V f _ => by
        simp only [G_apply]
        rw [integral_const_mul]
        have := integral_fintype_prod_eq_prod (𝕜 := ℂ) (Fin k) (E := fun _ => E4) (fun j => f j)
        unfold S
        rw [Finset.prod_mul_distrib, ← this]
      even := fun k i j _ V x _ _ => by
        simp only [G_apply, Function.comp]
        exact Equiv.prod_comp (Equiv.swap i j) fun a => l (V a)
      odd := fun k i j _ V x _ hi _ => by
        have z : l (V i) = 0 := by
          have : V i = -V i := hi
          have := congrArg l this
          rw [map_neg] at this
          linear_combination this / 2
        rw [G_apply, G_apply, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [z]),
          Finset.prod_eq_zero (Finset.mem_univ i) z, neg_zero] }
  trans k y x V _ := by simp only [G_apply]
  rot :=
    { covariant := fun k A B _ _ x x' _ _ V => by simp only [G_apply]; rfl
      null_rot := fun _ V hV => hV
      star_rot := fun A B A' B' _ _ V => by
        change (ops l W hl).star V - (ops l W hl).star V ∈ _
        rw [sub_self]; exact zero_mem _ }
  der k j V x μ _ := by
    simp only [G_apply]
    have z : ∏ a, l (Function.update V j ((ops l W hl).der μ (V j)) a) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Function.update_self]; exact map_zero l)
    rw [z]
    exact hasDerivAt_const _ _
  refl :=
    { positive := fun n c F F' _ r => by
        rw [form_eq c c F' F _ fun i => val_reflected hW (r i), square]; positivity
      real := fun w w' _ r => val_reflected hW r
      bounded := fun F F' Ft _ _ m => ⟨‖val (S l) (F' ++ F)‖, fun t ht => by
        rw [val_append, val_append, val_moved (m t ht)]⟩
      null_star := fun V hV => mem_null (by rw [star_apply hW, null_mem hV, map_zero])
      star_star := fun V => mem_null (by rw [map_sub, star_apply hW, star_apply hW, conj_conj, sub_self]) }
  bound V := by
    obtain ⟨C, s, C0, b⟩ := integral_bound
    refine ⟨0, ‖l V‖ * C, s, fun ε _ _ h _ _ n m c d F F' E K K' E' hF hK => ?_⟩
    have e1 : form (S l) c d E (fun j => (V, h) :: E' j) =
        conj (∑ i, c i * val (S l) (F i)) * ((l V * ∫ x, h x) * ∑ j, d j * val (S l) (K j)) := by
      rw [form_eq c d E _ (fun i => val (S l) (F i)) fun i => by
        obtain ⟨L, m, r⟩ := (hF i).2.2
        rw [val_reflected hW r, val_moved m]]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : val (S l) ((V, h) :: E' j) = (l V * ∫ x, h x) * val (S l) (K j) := by
        rw [← val_moved (hK j).2.2]; simp [val_eq]
      rw [this]; ring
    rw [e1, form_eq c c F' F _ fun i => val_reflected hW (hF i).2.1, form_eq d d K' K _ fun j => val_reflected hW (hK j).2.1,
      square, square, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), norm_mul, norm_mul, norm_mul, RCLike.norm_conj,
      pow_zero, div_one]
    have := mul_le_mul_of_nonneg_left (b h) (norm_nonneg (l V))
    calc _ = ‖l V‖ * ‖∫ x, h x‖ * (‖∑ i, c i * val (S l) (F i)‖ * ‖∑ j, d j * val (S l) (K j)‖) := by ring
      _ ≤ ‖l V‖ * (C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h) * (‖∑ i, c i * val (S l) (F i)‖ * ‖∑ j, d j * val (S l) (K j)‖) :=
        mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring

/-- For each label `W ≠ 0` all clauses hold in a model where `W` is not null. -/
theorem exists_model (W : Label) (hW : W ≠ 0) : ∃ S G o, Axioms S G o ∧ W ∉ null G := by
  classical
  obtain ⟨n, hn, min⟩ : ∃ n, W ∈ Label.dim n ∧ ∀ m < n, W ∉ Label.dim m :=
    ⟨Nat.find (label_exists_dim W), Nat.find_spec (label_exists_dim W), fun m h => Nat.find_min (label_exists_dim W) h⟩
  obtain ⟨N, hN, le⟩ : ∃ N : Submodule ℂ Label, W ∉ N ∧ ∀ m < n, Label.dim m ≤ N := by
    rcases n with _ | n
    · exact ⟨⊥, hW, fun m h => absurd h (Nat.not_lt_zero m)⟩
    · exact ⟨Label.dim n, min n n.lt_succ_self, fun m h => labelDim_mono (Nat.le_of_lt_succ h)⟩
  obtain ⟨f, f1, f2⟩ := N.exists_dual_map_eq_bot_of_nmem hN inferInstance
  have : ∃ l : Label →ₗ[ℂ] ℂ, l W = 1 ∧ ∀ m < n, ∀ V ∈ Label.dim m, l V = 0 := by
    refine ⟨(f W)⁻¹ • f, inv_mul_cancel₀ f1, fun m h V hV => ?_⟩
    have : f V ∈ N.map f := Submodule.mem_map_of_mem (le m h hV)
    rw [f2, Submodule.mem_bot] at this
    rw [LinearMap.smul_apply, this, smul_zero]
  obtain ⟨l, h1, h2⟩ := this
  have hl : ∀ m, W ∉ Label.dim m → ∀ V ∈ Label.dim m, l V = 0 := fun m h => by
    refine h2 m (lt_of_not_ge fun h' => h (labelDim_mono h' hn))
  exact ⟨S l, G l, ops l W hl, clauses h1, fun h => by rw [null_mem h] at h1; exact zero_ne_one h1⟩

end LatticeDag.FieldNodes.Model
