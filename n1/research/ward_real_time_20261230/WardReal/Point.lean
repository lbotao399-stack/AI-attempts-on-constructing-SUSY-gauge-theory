import WardReal.Word
import Recon.Proof.WordDensity

/-! # The Ward identity at points

The current is integrated against the gradient of a cutoff function; all other fields are at points. Both sides are continuous in these points, so the identity
for test functions gives the identity at points. -/

noncomputable section

open scoped SchwartzMap Topology ContDiff
open MeasureTheory Filter Set Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi
open Recon.Density (ins ins_contDiff ins_injective)

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace WardReal

/-! ## Lists -/

theorem insert_succ {A : Type*} {n : ℕ} (i : Fin (n + 1)) (p a : A) (u : Fin n → A) :
    (i.succ.insertNth (α := fun _ => A) p (Fin.cons a u : Fin (n + 1) → A) : Fin (n + 2) → A) = Fin.cons a (i.insertNth (α := fun _ => A) p u) := by
  symm
  rw [Fin.eq_insertNth_iff]
  refine ⟨by simp, funext fun c => ?_⟩
  refine Fin.cases ?_ (fun c => ?_) c
  · simp [Fin.removeNth, Fin.succ_succAbove_zero]
  · simp [Fin.removeNth, Fin.succ_succAbove_succ]

/-- The list of a tuple with one more entry `p` just before the entry `j`. -/
theorem list_insert {A : Type*} : ∀ {n : ℕ} (i : Fin (n + 1)) (j : Fin n), j.val = i.val → ∀ w : Fin n → A, ∃ l₁ l₂ : List A,
    (∀ p q : A, List.ofFn (i.insertNth (α := fun _ => A) p (update w j q)) = l₁ ++ p :: q :: l₂) ∧ (∀ q, List.ofFn (update w j q) = l₁ ++ q :: l₂) ∧
      ∀ x ∈ l₁ ++ l₂, ∃ a, a ≠ j ∧ x = w a
  | 0, _, j, _, _ => j.elim0
  | n + 1, i, j, ij, w => by
    obtain ⟨a, u, rfl⟩ : ∃ a u, w = Fin.cons a u := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · obtain rfl : j = 0 := Fin.ext ij
      refine ⟨[], List.ofFn u, fun p q => ?_, fun q => ?_, fun x hx => ?_⟩
      · rw [Fin.update_cons_zero, Fin.insertNth_zero', List.ofFn_cons, List.ofFn_cons]; rfl
      · rw [Fin.update_cons_zero, List.ofFn_cons]; rfl
      · obtain ⟨b, rfl⟩ := (List.mem_ofFn' _ _).1 (by simpa using hx)
        exact ⟨b.succ, Fin.succ_ne_zero _, by simp⟩
    · obtain ⟨j, rfl⟩ : ∃ j' : Fin n, j = j'.succ := ⟨⟨i.val, by have := j.2; simp only [Fin.val_succ] at ij; omega⟩, Fin.ext ij⟩
      obtain ⟨l₁, l₂, h1, h2, h3⟩ := list_insert i j (by simpa using ij) u
      refine ⟨a :: l₁, l₂, fun p q => ?_, fun q => ?_, fun x hx => ?_⟩
      · rw [← Fin.cons_update, insert_succ, List.ofFn_cons, h1]; rfl
      · rw [← Fin.cons_update, List.ofFn_cons, h2]; rfl
      · rcases List.mem_cons.1 (by simpa using hx : x ∈ a :: (l₁ ++ l₂)) with rfl | hx
        · exact ⟨0, (Fin.succ_ne_zero _).symm, by simp⟩
        · obtain ⟨b, hb, rfl⟩ := h3 x hx
          exact ⟨b.succ, fun e => hb (Fin.succ_injective _ e), by simp⟩

/-! ## From test functions to points -/

/-- A continuous function is zero at a point if its integrals against products of test functions near this point are zero. -/
theorem zero_at {n : ℕ} {y : Fin n → E4} (hy : Injective y) {ρ : ℝ} (hρ : 0 < ρ) {Θ : (Fin n → E4) → ℂ}
    (cΘ : ContinuousOn Θ (Set.pi univ fun a => Metric.ball (y a) ρ))
    (h : ∀ f : Fin n → Test, Sp f → (∀ a, tsupport (f a) ⊆ Metric.ball (y a) ρ) → ∫ x, Θ x * ∏ a, f a (x a) = 0) : Θ y = 0 := by
  by_contra ne
  have oB : IsOpen (Set.pi univ fun a => Metric.ball (y a) ρ) := isOpen_set_pi finite_univ fun a _ => Metric.isOpen_ball
  have yB : y ∈ Set.pi univ fun a => Metric.ball (y a) ρ := fun a _ => Metric.mem_ball_self hρ
  have ca : ContinuousAt Θ y := cΘ.continuousAt (oB.mem_nhds yB)
  have ev : ∀ᶠ x in 𝓝 y, Injective x ∧ ‖Θ x - Θ y‖ < ‖Θ y‖ / 2 :=
    (show ∀ᶠ x in 𝓝 y, Injective x from (injective_open n).mem_nhds hy).and
      (((ca.sub continuousAt_const).norm.eventually_lt continuousAt_const (by simpa using ne)))
  obtain ⟨ε, hε, ball⟩ := Metric.eventually_nhds_iff.1 ev
  set d := min ε ρ with hd
  have d0 : 0 < d := lt_min hε hρ
  have cl : ∀ x : Fin n → E4, (∀ j, dist (x j) (y j) ≤ d / 2) → Injective x ∧ ‖Θ x - Θ y‖ < ‖Θ y‖ / 2 :=
    fun x hx => ball ((dist_pi_le_iff (by positivity)).2 hx |>.trans_lt (by have := min_le_left ε ρ; linarith))
  let b (j : Fin n) : ContDiffBump (y j) := ⟨d / 4, d / 2, by positivity, by linarith⟩
  have cs (j) : HasCompactSupport fun x => ((b j).normed volume x : ℂ) :=
    (b j).hasCompactSupport_normed.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  let f (j : Fin n) : Test := (cs j).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (b j).contDiff_normed)
  have fe (j x) : f j x = ((b j).normed volume x : ℂ) := rfl
  have fs (j) : tsupport (f j) ⊆ Metric.closedBall (y j) (d / 2) := by
    have : tsupport (f j) ⊆ tsupport ((b j).normed volume) := closure_mono fun x hx => by
      intro q; exact hx (by rw [fe, q, Complex.ofReal_zero])
    rwa [(b j).tsupport_normed_eq] at this
  have fB (j) : tsupport (f j) ⊆ Metric.ball (y j) ρ := (fs j).trans (Metric.closedBall_subset_ball (by have := min_le_right ε ρ; linarith))
  have sf : Sp f := by
    refine ⟨cs, fun i j n => Set.disjoint_left.2 fun z hi hj => ?_⟩
    have := (cl (update (update y i z) j z) fun a => ?_).1
    · refine n (this ?_); rw [update_of_ne n, update_self, update_self]
    · by_cases q : a = j
      · subst q; rw [update_self]; exact fs a hj
      · rw [update_of_ne q]
        by_cases q' : a = i
        · subst q'; rw [update_self]; exact fs a hi
        · rw [update_of_ne q', dist_self]; positivity
  have z := h f sf fB
  let p : (Fin n → E4) → ℝ := fun x => ∏ j, (b j).normed volume (x j)
  have pe (x : Fin n → E4) : ∏ j, f j (x j) = (p x : ℂ) := by simp only [fe, p, Complex.ofReal_prod]
  have p0 (x) : 0 ≤ p x := Finset.prod_nonneg fun j _ => (b j).nonneg_normed _
  have p1 : ∫ x, p x = 1 := by
    rw [integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_one fun j _ => (b j).integral_normed
  have pc : Continuous fun x : Fin n → E4 => ∏ j, f j (x j) := (prod_smooth f).continuous
  have kc : HasCompactSupport fun x : Fin n → E4 => ∏ j, f j (x j) := HasCompactSupport.intro (box_compact sf) fun x hx => prod_out hx
  have pi' : Integrable fun x : Fin n → E4 => ∏ j, f j (x j) := pc.integrable_of_hasCompactSupport kc
  have ip : Integrable p := by
    have := pi'.re
    refine this.congr (Eventually.of_forall fun x => ?_)
    beta_reduce; rw [pe]; exact Complex.ofReal_re _
  have iΘ : Integrable fun x : Fin n → E4 => Θ x * ∏ j, f j (x j) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := box f) fun x hx => ?_).mp ?_
    · by_contra n
      exact hx (by beta_reduce; rw [prod_out n, mul_zero])
    · refine ContinuousOn.integrableOn_compact (box_compact sf) ?_
      exact ((cΘ.mono (fun x (hx : x ∈ box f) a _ => fB a (hx a trivial)))).mul pc.continuousOn
  have dd : Θ y = -∫ x : Fin n → E4, (Θ x - Θ y) * ∏ j, f j (x j) := by
    simp only [sub_mul]
    rw [integral_sub iΘ (pi'.const_mul _), z, integral_const_mul]
    have io : ∫ x, (p x : ℂ) = ((∫ x, p x : ℝ) : ℂ) := integral_ofReal
    simp only [pe]
    rw [io, p1]; simp
  have bd : ‖Θ y‖ ≤ ‖Θ y‖ / 2 := by
    conv_lhs => rw [dd, norm_neg]
    calc _ ≤ ∫ x, ‖Θ y‖ / 2 * p x := by
          refine norm_integral_le_of_norm_le (ip.const_mul _) (Eventually.of_forall fun x => ?_)
          rw [norm_mul, pe, Complex.norm_real, Real.norm_of_nonneg (p0 x)]
          by_cases m : x ∈ box f
          · exact mul_le_mul_of_nonneg_right (cl x fun j => fs j (m j trivial)).2.le (p0 x)
          · have : p x = 0 := by have := pe x; rw [prod_out m] at this; exact_mod_cast this.symm
            rw [this]; simp
      _ = _ := by rw [integral_const_mul, p1, mul_one]
  have : 0 < ‖Θ y‖ := norm_pos_iff.2 ne
  linarith

/-- The integral over the marked point can be done first. -/
theorem integral_ins' {n : ℕ} (i : Fin (n + 1)) {F : (Fin (n + 1) → E4) → ℂ} (hF : Integrable F) :
    Integrable (fun y : Fin n → E4 => ∫ x : E4, F (ins i x y)) ∧ ∫ a, F a = ∫ y : Fin n → E4, ∫ x : E4, F (ins i x y) := by
  have m := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E4) i).symm
  have t := (m.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF
  refine ⟨Integrable.integral_prod_right t, ?_⟩
  rw [← m.integral_comp' F]
  exact integral_prod_symm _ t

/-! ## The identity -/

variable {T : Theory} {K : Ker T.L} {om : Word T.L → ℂ} {J : Fin 4 → T.L} {δ : Module.End ℂ T.L}

/-- The kernel with the current at `X`, times the gradient of the cutoff function. -/
def fluxAt (K : Ker T.L) (J : Fin 4 → T.L) {n : ℕ} (i : Fin (n + 1)) (v : Fin n → T.L) (F : Test) (y : Fin n → E4) (X : E4) : ℂ :=
  ∑ μ, K (n + 1) (ins i X y) (i.insertNth (α := fun _ => T.L) (J μ) v) * partialT μ F X

/-- **The Ward identity at points.** -/
theorem ward_point (cl : Clauses T K) (r : Rep K om) (oJ : ∀ μ, T.par (J μ) = -J μ) (w : Ward T om J δ) {n : ℕ} (i : Fin (n + 1)) (j : Fin n)
    (ij : j.val = i.val) (v : Fin n → T.L) (hv : Homg T (v j)) {y : Fin n → E4} (hy : Injective y) {F : Test} (cF : HasCompactSupport F)
    {O : Set E4} (hO : IsOpen O) (yO : y j ∈ O) (O1 : ∀ x ∈ O, F x = 1) (far : ∀ a, a ≠ j → y a ∉ tsupport F) :
    ∫ X, fluxAt K J i v F y X = K n y (update v j (δ (v j))) := by
  -- a radius for all points
  let N : Fin n → Set E4 := fun a => if a = j then O else (tsupport F)ᶜ
  have oN (a) : IsOpen (N a) := by
    simp only [N]; split_ifs
    exacts [hO, (isClosed_tsupport _).isOpen_compl]
  have yN (a) : y a ∈ N a := by
    by_cases e : a = j
    · simp only [N, e, if_true]; exact yO
    · simp only [N, e, if_false]; exact far a e
  have ev : ∀ᶠ x in 𝓝 y, Injective x ∧ ∀ a, x a ∈ N a := by
    refine (show ∀ᶠ x in 𝓝 y, Injective x from (injective_open n).mem_nhds hy).and (eventually_all.2 fun a => ?_)
    exact (continuous_apply a).continuousAt.eventually_mem ((oN a).mem_nhds (yN a))
  obtain ⟨ρ, hρ, ball⟩ := Metric.eventually_nhds_iff.1 ev
  set B : Set (Fin n → E4) := Set.pi univ fun a => Metric.ball (y a) ρ with hB
  have inB (x) (hx : x ∈ B) : Injective x ∧ ∀ a, x a ∈ N a := ball ((dist_pi_lt_iff hρ).2 fun a => hx a trivial)
  have ballN (a) : Metric.ball (y a) ρ ⊆ N a := fun z hz => by
    have := (inB (update y a z) fun b _ => ?_).2 a
    · rwa [update_self] at this
    · by_cases e : b = a
      · subst e; rw [update_self]; exact hz
      · rw [update_of_ne e]; exact Metric.mem_ball_self hρ
  -- continuity
  have cI : ContinuousOn (uncurry (fluxAt K J i v F)) (B ×ˢ univ) := by
    change ContinuousOn (fun p : (Fin n → E4) × E4 => ∑ μ, K (n + 1) (ins i p.2 p.1) (i.insertNth (α := fun _ => T.L) (J μ) v) * partialT μ F p.2) _
    refine continuousOn_finset_sum _ fun μ _ => ?_
    rintro ⟨x, X⟩ ⟨hx, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hX : X ∈ tsupport (partialT μ F)
    · have ne (a) : X ≠ x a := fun e => by
        have m := (inB x hx).2 a
        by_cases q : a = j
        · simp only [N, q, if_true] at m
          exact Set.disjoint_left.1 (partial_away hO O1) hX (by rw [e, q]; exact m)
        · simp only [N, q, if_false] at m
          exact m (e ▸ partial_support μ F hX)
      have inj := ins_injective i (inB x hx).1 ne
      have c1 : ContinuousAt (fun z => K (n + 1) z (i.insertNth (α := fun _ => T.L) (J μ) v)) (ins i X x) :=
        (cl.smooth _ _).continuousOn.continuousAt ((injective_open _).mem_nhds inj)
      have c2 : Continuous fun p : (Fin n → E4) × E4 => ins i p.2 p.1 := (ins_contDiff i).continuous.comp continuous_swap
      exact (ContinuousAt.comp (f := fun p : (Fin n → E4) × E4 => ins i p.2 p.1) (x := (x, X)) c1 c2.continuousAt).mul
        ((partialT μ F).continuous.comp continuous_snd).continuousAt
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [((isClosed_tsupport _).isOpen_compl.preimage continuous_snd).mem_nhds (show (x, X) ∈ Prod.snd ⁻¹' (tsupport (partialT μ F))ᶜ from hX)] with p hp
      simp only [image_eq_zero_of_nmem_tsupport hp, mul_zero]
  have c1 : ContinuousOn (fun x => ∫ X, fluxAt K J i v F x X) B := by
    refine continuousOn_integral_of_compact_support (k := tsupport F) cF cI fun x X _ hX => ?_
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [image_eq_zero_of_nmem_tsupport fun q => hX (partial_support μ F q), mul_zero]
  have c2 : ContinuousOn (fun x => K n x (update v j (δ (v j)))) B := (cl.smooth _ _).continuousOn.mono fun x hx => (inB x hx).1
  refine sub_eq_zero.1 (zero_at hy hρ (Θ := fun x => (∫ X, fluxAt K J i v F x X) - K n x (update v j (δ (v j)))) (c1.sub c2) fun f sf fB => ?_)
  -- the identity for test functions
  obtain ⟨l₁, l₂, h1, h2, h3⟩ := list_insert i j ij fun a => (v a, f a)
  have e0 : update (fun a => (v a, f a)) j (v j, f j) = fun a => (v a, f a) := update_eq_self j fun a => (v a, f a)
  have fN (a) : tsupport (f a) ⊆ N a := (fB a).trans (ballN a)
  have s0 : SepA (tests (l₁ ++ (v j, f j) :: l₂)) := by rw [← h2, e0]; exact (sepA_tests _).2 sf
  have s1 : SepA (f j :: tests (l₁ ++ l₂)) := sepA_perm (by simp [tests, List.perm_middle]) s0
  have fO : tsupport (f j) ⊆ O := by simpa [N] using fN j
  have far' : ∀ g ∈ tests (l₁ ++ l₂), Disjoint (tsupport F) (tsupport g) := fun g hg => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
    obtain ⟨a, ha, rfl⟩ := h3 x hx
    have := fN a
    simp only [N, ha, if_false] at this
    exact disjoint_of_subset_right this disjoint_compl_right
  have W := ward_homg cl r oJ w hv (f j) F cF ⟨O, hO, fO, O1⟩ l₁ l₂ s1 far'
  have sd (μ) : Sp fun a => (i.insertNth (α := fun _ => T.L × Test) (J μ, partialT μ F) (fun a => (v a, f a)) a).2 := by
    refine (sepA_tests _).1 ?_
    rw [← e0, h1]
    refine sepA_perm ?_ (sep_flux s1 cF ⟨O, hO, fO, O1⟩ far' μ)
    simp only [tests, List.map_append, List.map_cons]
    exact (List.perm_middle.symm.cons _).trans List.perm_middle.symm
  -- the left side
  let H (μ : Fin 4) (x : Fin (n + 1) → E4) : ℂ := K (n + 1) x (i.insertNth (α := fun _ => T.L) (J μ) v) * ∏ a, (i.insertNth (α := fun _ => Test) (partialT μ F) f) a (x a)
  have e1 (p : T.L) (g : Test) : (fun a : Fin (n + 1) => (i.insertNth (α := fun _ => T.L × Test) (p, g) (fun a => (v a, f a)) a).1) = i.insertNth (α := fun _ => T.L) p v := by
    rw [Fin.eq_insertNth_iff]; exact ⟨by simp, funext fun c => by simp [Fin.removeNth]⟩
  have e2 (p : T.L) (g : Test) : (fun a : Fin (n + 1) => (i.insertNth (α := fun _ => T.L × Test) (p, g) (fun a => (v a, f a)) a).2) = i.insertNth (α := fun _ => Test) g f := by
    rw [Fin.eq_insertNth_iff]; exact ⟨by simp, funext fun c => by simp [Fin.removeNth]⟩
  have L (μ) : om (l₁ ++ (J μ, partialT μ F) :: (v j, f j) :: l₂) = ∫ x, H μ x := by
    rw [← h1, e0]
    refine (r (n + 1) (i.insertNth (α := fun _ => T.L × Test) (J μ, partialT μ F) fun a => (v a, f a)) (sd μ)).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have a := e1 (J μ) (partialT μ F)
    have b := fun c => congrFun (e2 (J μ) (partialT μ F)) c
    simp only at b
    simp only [H, a, b]
  have iH (μ) : Integrable (H μ) := by
    have s := sd μ
    rw [e2] at s
    exact dens_integrable cl _ s
  have R : om (l₁ ++ (δ (v j), f j) :: l₂) = ∫ x, K n x (update v j (δ (v j))) * ∏ a, f a (x a) := by
    rw [← h2, rep_upd r _ _ _ _ (by simpa using sf)]
    simp
  have q (x : Fin n → E4) (X : E4) : ∑ μ, H μ (ins i X x) = fluxAt K J i v F x X * ∏ a, f a (x a) := by
    simp only [fluxAt, Finset.sum_mul, H]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Fin.prod_univ_succAbove _ i]
    simp [mul_assoc]
  obtain ⟨i1, i2⟩ := integral_ins' i (integrable_finset_sum _ fun μ _ => iH μ)
  simp only [L] at W
  rw [← integral_finset_sum _ fun μ _ => iH μ, i2, R] at W
  simp only [q, integral_mul_const] at W i1
  beta_reduce
  simp only [sub_mul]
  rw [integral_sub i1 (dens_integrable cl _ sf), W, sub_self]

end WardReal
