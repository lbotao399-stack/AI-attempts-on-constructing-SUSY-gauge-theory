import Recon.Proof.OpeStable

/-!
# The node `Slope`: the derivative by `y_α` of the free product is the free product with `D_α`

`PSl A`: the free product with `A` has a derivative `T` (linear in the second factor), and `T V` differs from the free product with `Dd α A` by
weights
above `2n + 4`. The difference comes only from the last order of the Taylor polynomials; the contractions are exact by `PropDer`.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

variable {α : Fin 2} {u : E4}

/-! ## The contractions -/

/-- Multiplication of a letter by `μ_α μ̄_-`. -/
def dl (α : Fin 2) : Lett →ₗ[ℂ] Lett := cw (.prodMap (.mulLeft ℂ (μ α * μb 0)) (.mulLeft ℂ (μ α * μb 0)))
theorem dl_apply (l : Lett) (c) : dl α l c = (μ α * μb 0 * (l c).1, μ α * μb 0 * (l c).2) := rfl
theorem dl_l₁ (c p) : dl α (l₁ c p) = l₁ c (μ α * μb 0 * p) := (cw_single _ _ _).trans (by simp [mul_assoc])
theorem dl_l₂ (c p) : dl α (l₂ c p) = l₂ c (μ α * μb 0 * p) := (cw_single _ _ _).trans (by simp [mul_assoc])

theorem Dy.num {f : E4 → ℂ} {f' : ℂ} (h : Dy α u f f') : Dy α u (fun v => algebraMap ℂ Alg (f v)) (algebraMap ℂ _ f') := h.map
    (Algebra.linearMap ℂ Alg)

theorem dy_pair (pd : PropDer) (hu : u ≠ 0) (ε : ℂ) (l l' : Lett) : Dy α u (fun v => pair ε v l l') (pair ε u (dl α l) l') := by
  have h (f : Spin) : Dy α u (fun v => FreeModel.prop v f) (FreeModel.prop u (μ α * μb 0 * f)) := by
    have := Dy.smul (α := α) (fun v => FreeModel.prop v f) (1 : ℂ) (((prop_smooth f).contDiffAt
        (isOpen_compl_singleton.mem_nhds hu)).differentiableAt (by simp))
    simpa only [smul_eq_mul, mul_one, pd α f u hu] using this
  simp only [pair_apply]
  refine Dy.sum _ _ _ fun c _ => (h _).cast (congrArg _ ?_)
  rw [dl_apply]; simp only [mul_add, mul_smul_comm, mul_assoc]

theorem dy_cE (pd : PropDer) (hu : u ≠ 0) (l : Lett) (V : Alg) : Dy α u (fun v => cE v l V) (cE u (dl α l) V) := by
  refine ind (C := fun V => Dy α u (fun v => cE v l V) (cE u (dl α l) V)) (fun r => ?_) (fun l' => ?_) (fun l' => ?_) (fun x y hx hy => ?_)
    (fun x y hx hy => ?_) V <;> beta_reduce at *
  · simp only [cE_c]; exact .const 0
  · simp only [cE_ev, LinearMap.neg_apply]; exact ((dy_pair pd hu 1 l l').map (-LinearMap.id)).num
  · simp only [cE_od]; exact .const 0
  · simp only [cE_mul]
    exact (Dy.add _ _ _ _ ((Dy.const x).mul hy) (hx.mul (.const y))).cast (by simp)
  · simp only [map_add]; exact .add _ _ _ _ hx hy
theorem dy_cO (pd : PropDer) (hu : u ≠ 0) (l : Lett) (V : Alg) : Dy α u (fun v => cO v l V) (cO u (dl α l) V) := by
  refine ind (C := fun V => Dy α u (fun v => cO v l V) (cO u (dl α l) V)) (fun r => ?_) (fun l' => ?_) (fun l' => ?_) (fun x y hx hy => ?_)
    (fun x y hx hy => ?_) V <;> beta_reduce at *
  · simp only [cO_c]; exact .const 0
  · simp only [cO_ev]; exact .const 0
  · simp only [cO_od]; exact (dy_pair pd hu (-1) l l').num
  · simp only [cO_mul]
    exact (Dy.add _ _ _ _ ((Dy.const (par x)).mul hy) (hx.mul (.const y))).cast (by simp)
  · simp only [map_add]; exact .add _ _ _ _ hx hy

/-! ## The Taylor polynomial -/

theorem dy_tk (k : ℕ) : Dy α u (fun v => tk v k) (μ α * μb 0 * if k = 0 then 0 else tk u (k - 1)) := by
  have h : Dy α u (fun v => ∑ β, (.C (z v β) * μ β * μb 1 + .C (y v β) * μ β * μb 0 : Spin)) (μ α * μb 0) := by
    simp only [mul_assoc]
    refine (Dy.sum _ _ _ fun β _ => Dy.add _ _ _ _ (Dy.C ((z_smooth β).differentiable (by simp) u) _)
      (Dy.C ((y_smooth β).differentiable (by simp) u) _)).cast ?_
    simp only [dy_z, dy_y, map_zero, zero_mul, zero_add]
    rw [Finset.sum_eq_single α (fun β _ hβ => by rw [if_neg hβ.symm]; simp) (fun h => absurd (Finset.mem_univ _) h)]; simp
  refine ((Dy.const (.C ((k.factorial : ℂ)⁻¹) : Spin)).mul (h.pow k)).cast ?_
  rcases k with _ | k
  · simp
  · have e : (.C (((k + 1).factorial : ℂ)⁻¹) * ((k + 1 : ℕ) : Spin) : Spin) = .C ((k.factorial : ℂ)⁻¹) := by
      rw [← map_natCast (MvPolynomial.C (σ := Fin 2 ⊕ Fin 2) (R := ℂ)), ← map_mul]; congr 1
      rw [Nat.factorial_succ]; push_cast
      have : (k + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero k
      rw [mul_inv, mul_right_comm, inv_mul_cancel₀ this, one_mul]
    rw [if_neg k.succ_ne_zero, tk, Nat.add_sub_cancel, ← e]; ring
theorem dy_tay (n : ℕ) : Dy α u (tay n) (μ α * μb 0 * (tay n u - tk u n)) := by
  refine (Dy.sum (Finset.range (n + 1)) (fun k v => tk v k) _ fun k _ => dy_tk k).cast ?_
  rw [← Finset.mul_sum, Finset.sum_range_succ', tay_eq, Finset.sum_range_succ]
  simp

/-! ## The recursion -/

theorem Dd_sg (σ : ℂ) (x : Alg) : Dd α (sg σ x) = sg σ (Dd α x) := by
  refine ind (C := fun x => Dd α (sg σ x) = sg σ (Dd α x)) (fun r => ?_) (fun l => ?_) (fun l => ?_) (fun x y hx hy => ?_)
    (fun x y hx hy => ?_) x <;> beta_reduce at *
  · rw [AlgHom.commutes, (isDer_Dd α).c, map_zero]
  · rw [sg_ev, Dd_ev, sg_ev]
  · rw [sg_od, map_smul, Dd_od, sg_od]
  · simp only [map_mul, Dd_mul, map_add, hx, hy]
  · simp only [map_add, hx, hy]

/-- The derivative of the free product with the first factor `A`. -/
def PSl (α : Fin 2) (n : ℕ) (u : E4) (A : Alg) : Prop := ∃ T : Module.End ℂ Alg, (∀ V, Dy α u (fun v => ope n v A V) (T V)) ∧
  ∀ V ∈ Wd Set.univ, T V - ope n u (Dd α A) V ∈ Wd (Set.Ioi (2 * n + 4))

/-- One more letter `f p`, with the contraction `K`. -/
theorem psl_step {n : ℕ} (f : Spin →ₗ[ℂ] Alg) (K : E4 → Spin → Module.End ℂ Alg) (σ : ℂ)
    (re : ∀ p v A V, ope n v (f p * A) V = f (tay n v * p) * ope n v A V + ope n v (sg σ A) (K v p V))
    (kd : ∀ p V, Dy α u (fun v => K v p V) (K u (μ α * μb 0 * p) V)) (kw : ∀ p, ∀ V ∈ Wd Set.univ, K u p V ∈ Wd Set.univ)
    (dd : ∀ p, Dd α (f p) = f (μ α * μb 0 * p)) {p : Spin} (fw : f (tay n u * p) ∈ Wd Set.univ)
    (fw' : f (μ α * μb 0 * tk u n * p) ∈ Wd (Set.Ioi (2 * n + 4))) {L : List Name} (hL : ∀ l ∈ L, l.Good) (ih : PSl α n u (word L)) :
    PSl α n u (f p * word L) := by
  obtain ⟨T, hT, hd⟩ := ih
  obtain ⟨r, hr⟩ := sg_word σ L
  have hr' : sg σ (Dd α (word L)) = r • Dd α (word L) := by rw [← Dd_sg, hr, map_smul]
  refine ⟨.mulLeft ℂ (f (μ α * μb 0 * (tay n u - tk u n) * p)) ∘ₗ ope n u (word L) + .mulLeft ℂ (f (tay n u * p)) ∘ₗ T +
    r • (T ∘ₗ K u p + ope n u (word L) ∘ₗ K u (μ α * μb 0 * p)), fun V => ?_, fun V hV => ?_⟩
  · simp only [re, hr, map_smul, LinearMap.smul_apply]
    exact Dy.add _ _ _ _ ((((dy_tay n).map (.mulRight ℂ p)).map f).mul (hT V)) (((kd p V).app hT).map (r • .id))
  · have e : (LinearMap.mulLeft ℂ (f (μ α * μb 0 * (tay n u - tk u n) * p)) ∘ₗ ope n u (word L) + .mulLeft ℂ (f (tay n u * p)) ∘ₗ T +
        r • (T ∘ₗ K u p + ope n u (word L) ∘ₗ K u (μ α * μb 0 * p))) V - ope n u (Dd α (f p * word L)) V =
        f (tay n u * p) * (T V - ope n u (Dd α (word L)) V) - f (μ α * μb 0 * tk u n * p) * ope n u (word L) V +
          r • (T (K u p V) - ope n u (Dd α (word L)) (K u p V)) := by
      have s : f (μ α * μb 0 * (tay n u - tk u n) * p) = f (tay n u * (μ α * μb 0 * p)) - f (μ α * μb 0 * tk u n * p) := by
        rw [← map_sub]; congr 1; ring
      simp only [Dd_mul, dd, map_add, LinearMap.add_apply, re, hr, hr', map_smul, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]
      rw [s]
      simp only [smul_add, smul_sub, sub_mul, mul_sub]
      abel
    rw [e]
    refine add_mem (sub_mem (mul_mem (S := Set.univ) ?_ fw (hd V hV)) (mul_mem (S' := Set.univ) ?_ fw' (ope_wd n u (word_mem hL trivial) hV)))
      (Submodule.smul_mem _ _ (hd _ (kw p V hV)))
    · exact fun a _ b hb => Nat.lt_add_left a hb
    · exact fun a ha b _ => Nat.lt_add_right b ha

theorem last_wd (n u) {a b : ℕ} {p : Spin} (hp : p ∈ Bi a b) (hab : 1 ≤ a + b) (f : Spin →ₗ[ℂ] Alg)
    (hf : ∀ k q, q ∈ Bi (a + k) (b + k) → f q ∈ Wd {a + b + 2 * k + 2}) : f (μ α * μb 0 * tk u n * p) ∈ Wd (Set.Ioi (2 * n + 4)) := by
  refine Wd_mono ?_ (hf (n + 1) _ (bi_cast (bi_mul (bi_mul (bi_mul (bi_μ α) (bi_μb 0)) (tk_bi u n)) hp) (by ring) (by ring)))
  simp only [Set.singleton_subset_iff, Set.mem_Ioi]; omega

theorem psl_word (pd : PropDer) (hu : u ≠ 0) (n : ℕ) (L : List Name) (hL : ∀ l ∈ L, l.Good) : PSl α n u (word L) := by
  induction L with
  | nil =>
    refine ⟨0, fun V => ?_, fun V _ => ?_⟩
    · simp only [word_nil, ope_one]; exact .const V
    · rw [word_nil, (isDer_Dd α).one]; simp
  | cons l L ih =>
    have hL' : ∀ l ∈ L, l.Good := fun l hl => hL l (by simp [hl])
    have ih := ih hL'
    rw [word_cons]
    refine letter_ind (C := fun _ x => PSl α n u (x * word L)) (fun c k p hp => ?_) (fun c k p hp => ?_) (fun c k p hp => ?_) (fun c k p hp => ?_)
      (hL l (by simp))
    · have hf : ∀ j q, q ∈ Bi (k + 1 + j) (k + j) → lamL c q ∈ Wd {k + 1 + (k) + 2 * j + 2} := fun j q hq => lam_mem c hq (by ring) (by simp; ring)
      exact psl_step (lamL c) (fun v p => cO v (l₁ c p)) (-1) (fun p v A V => by rw [← par_eq]; exact ope_lam n v A V c p)
        (fun p V => (dy_cO pd hu _ V).cast (by rw [dl_l₁])) (fun p V => cO_wd u _) (Dd_lam _ _) ((tay_wd u hp (by omega) (lamL c) hf).1 n)
        (last_wd n u hp (by omega) (lamL c) hf) hL' ih
    · have hf : ∀ j q, q ∈ Bi (k + j) (k + 1 + j) → lambL c q ∈ Wd {k + (k + 1) + 2 * j + 2} := fun j q hq => lamb_mem c hq (by ring)
        (by simp; ring)
      exact psl_step (lambL c) (fun v p => cO v (l₂ c p)) (-1) (fun p v A V => by rw [← par_eq]; exact ope_lamb n v A V c p)
        (fun p V => (dy_cO pd hu _ V).cast (by rw [dl_l₂])) (fun p V => cO_wd u _) (Dd_lamb _ _) ((tay_wd u hp (by omega) (lambL c) hf).1 n)
        (last_wd n u hp (by omega) (lambL c) hf) hL' ih
    · have hf : ∀ j q, q ∈ Bi (k + 2 + j) (k + j) → FfL c q ∈ Wd {k + 2 + (k) + 2 * j + 2} := fun j q hq => Ff_mem c hq (by ring) (by simp; ring)
      exact psl_step (FfL c) (fun v p => cE v (l₁ c p)) 1 (fun p v A V => by rw [sg_one]; exact ope_Ff n v A V c p)
        (fun p V => (dy_cE pd hu _ V).cast (by rw [dl_l₁])) (fun p V => cE_wd u _) (Dd_Ff _ _) ((tay_wd u hp (by omega) (FfL c) hf).1 n)
        (last_wd n u hp (by omega) (FfL c) hf) hL' ih
    · have hf : ∀ j q, q ∈ Bi (k + j) (k + 2 + j) → FbarL c q ∈ Wd {k + (k + 2) + 2 * j + 2} := fun j q hq => Fbar_mem c hq (by ring)
        (by simp; ring)
      exact psl_step (FbarL c) (fun v p => cE v (l₂ c p)) 1 (fun p v A V => by rw [sg_one]; exact ope_Fbar n v A V c p)
        (fun p V => (dy_cE pd hu _ V).cast (by rw [dl_l₂])) (fun p V => cE_wd u _) (Dd_Fbar _ _) ((tay_wd u hp (by omega) (FbarL c) hf).1 n)
        (last_wd n u hp (by omega) (FbarL c) hf) hL' ih

/-- **The node `Slope`.** -/
theorem slope (pd : PropDer) : Slope := by
  intro α n ℓ hℓ A hA V hV u hu
  suffices h : Dy α u (fun v => ℓ (ope n v A V)) (ℓ (ope n u (Dd α A) V)) from h.dy.2
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, rfl⟩ := hx
    obtain ⟨T, hT, hd⟩ := psl_word (α := α) pd hu n L hL.1
    refine ((hT V).map ℓ).cast (sub_eq_zero.1 ?_)
    rw [← map_sub]
    refine hℓ _ ?_
    rw [hi_eq]; exact Wd_mono Set.subset_union_right (hd V hV)
  | zero => simpa using Dy.const (α := α) (u := u) (0 : ℂ)
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply]; exact .add _ _ _ _ hx hy
  | smul c x _ hx => simp only [map_smul, LinearMap.smul_apply]; exact hx.map (c • .id)

example : PropDer → Slope := slope

end Recon.Free
#print axioms Recon.Free.slope
