import Recon.Compose.Points
import Recon.Stmt.Swap

/-! Attack on `WedgeExchange`: proved from `EuclidUnique` and `PlaneRotation`. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon.Wedge

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-- The open forward cone, for the imaginary part. -/
def Fwd (v : Fin 4 → ℂ) : Prop := 0 < (v 0).im ∧ ∑ s : Fin 3, (v s.succ).im ^ 2 < (v 0).im ^ 2

/-- The rotation of one vector. -/
def rv (e : Fin 3 → ℝ) (θ : ℝ) (v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  Fin.cons (Real.cos θ * v 0 + Real.sin θ * I * ∑ s, e s * v s.succ)
    fun s => v s.succ + ((Real.cos θ - 1) * ∑ s, e s * v s.succ + Real.sin θ * I * v 0) * e s

variable {n : ℕ} {e : Fin 3 → ℝ} {θ : ℝ}

theorem rot_sub (z : Fin n → Fin 4 → ℂ) (a b : Fin n) (μ : Fin 4) :
    planeRot e θ z b μ - planeRot e θ z a μ = rv e θ (fun ν => z b ν - z a ν) μ := by
  refine Fin.cases ?_ (fun s => ?_) μ <;> simp [planeRot, rv, Fin.sum_univ_three] <;> ring

theorem fwd_open : IsOpen {v | Fwd v} := by
  have c (μ : Fin 4) : Continuous fun v : Fin 4 → ℂ => (v μ).im := Complex.continuous_im.comp (continuous_apply μ)
  exact (isOpen_lt continuous_const (c 0)).inter
    (isOpen_lt (continuous_finsetSum _ fun s _ => (c s.succ).pow 2) ((c 0).pow 2))

theorem mem_tube {z : Fin n → Fin 4 → ℂ} : z ∈ tube n ↔ ∀ a b : Fin n, a.val + 1 = b.val → Fwd fun μ => z b μ - z a μ := Iff.rfl

/-- A real difference in the wedge goes to the open cone, for each angle between `0` and `π`. -/
theorem wedge_fwd (he : ∑ s, e s ^ 2 = 1) (h0 : 0 < θ) (h1 : θ < Real.pi) {v : Fin 4 → ℂ} (r : ∀ μ, (v μ).im = 0)
    (w : |(v 0).re| < ∑ s : Fin 3, e s * (v s.succ).re) : Fwd (rv e θ v) := by
  have sp := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have a : (rv e θ v 0).im = Real.sin θ * ∑ s : Fin 3, e s * (v s.succ).re := by
    simp [rv, Fin.sum_univ_three, r, -Complex.ofReal_sin, -Complex.ofReal_cos]
  have b (s : Fin 3) : (rv e θ v s.succ).im = Real.sin θ * (v 0).re * e s := by
    simp [rv, Fin.sum_univ_three, r, -Complex.ofReal_sin, -Complex.ofReal_cos]
  have p := (abs_nonneg _).trans_lt w
  refine ⟨by rw [a]; positivity, ?_⟩
  simp only [a, b]
  have : ∑ s : Fin 3, (Real.sin θ * (v 0).re * e s) ^ 2 = Real.sin θ ^ 2 * (v 0).re ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum, he, mul_one]
  rw [this, mul_pow]
  have q : (v 0).re ^ 2 < (∑ s : Fin 3, e s * (v s.succ).re) ^ 2 := sq_lt_sq.mpr (w.trans_le (le_abs_self _))
  gcongr

theorem rv_zero (v : Fin 4 → ℂ) : rv e 0 v = v := by
  funext μ
  refine Fin.cases ?_ (fun s => ?_) μ <;> simp [rv]

theorem rv_cont : Continuous fun q : ℝ × (Fin 4 → ℂ) => rv e q.1 q.2 := by
  refine continuous_pi fun μ => ?_
  refine Fin.cases ?_ (fun s => ?_) μ <;> simp only [rv, Fin.cons_zero, Fin.cons_succ] <;> fun_prop

/-- One small angle turns all points of a compact set at the wedge into the tube. -/
theorem angle (he : ∑ s, e s ^ 2 = 1) {i j : Fin n} (ij : i.val + 1 = j.val) {C : Set (Fin n → Fin 4 → ℂ)} (hC : IsCompact C)
    (sub : C ⊆ atWedge e i j) : ∃ θ, 0 < θ ∧ θ < Real.pi / 2 ∧ ∀ p ∈ C, planeRot e θ p ∈ tube n := by
  let O : Set (ℝ × (Fin n → Fin 4 → ℂ)) := {q | ∀ a b : Fin n, a.val + 1 = b.val → a ≠ i → Fwd (rv e q.1 fun μ => q.2 b μ - q.2 a μ)}
  have oO : IsOpen O := by
    have : O = ⋂ a : Fin n, ⋂ b : Fin n, ⋂ _ : a.val + 1 = b.val, ⋂ _ : a ≠ i, {q | Fwd (rv e q.1 fun μ => q.2 b μ - q.2 a μ)} := by
      ext; simp [O]
    rw [this]
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => ?_
    exact fwd_open.preimage (rv_cont.comp (by fun_prop : Continuous fun q : ℝ × (Fin n → Fin 4 → ℂ) => (q.1, fun μ => q.2 b μ - q.2 a μ)))
  obtain ⟨u, v, ou, _, hu, hv, uv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) hC oO (by
    rintro ⟨t, p⟩ ⟨rfl, hp⟩ a b ab ai
    simp only [rv_zero]
    exact (sub hp).1 a b ab ai)
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp ou 0 (hu rfl)
  have pp := Real.pi_pos
  refine ⟨min (r / 2) (Real.pi / 4), by positivity, (min_le_right _ _).trans_lt (by linarith), fun p hp => ?_⟩
  set θ := min (r / 2) (Real.pi / 4) with hθ
  have t0 : 0 < θ := by positivity
  have tu : θ ∈ u := hr (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos t0]; exact (min_le_left _ _).trans_lt (by linarith))
  rw [mem_tube]
  intro a b ab
  simp only [rot_sub]
  by_cases ai : a = i
  · subst ai
    obtain rfl : b = j := Fin.ext (by omega)
    exact wedge_fwd he t0 ((min_le_right _ _).trans_lt (by linarith)) (sub hp).2.1 (by simpa using (sub hp).2.2)
  · exact uv (Set.mk_mem_prod tu (hv hp)) a b ab ai

theorem rot_diff : Differentiable ℂ (planeRot e θ : (Fin n → Fin 4 → ℂ) → _) := by
  refine differentiable_pi.mpr fun j => differentiable_pi.mpr fun μ => ?_
  refine Fin.cases ?_ (fun s => ?_) μ <;> simp only [planeRot, Fin.cons_zero, Fin.cons_succ] <;> fun_prop

theorem rot_convex : Convex ℝ {p : Fin n → Fin 4 → ℂ | planeRot e θ p ∈ tube n} := by
  intro p hp q hq a b ha hb hab
  have l : planeRot e θ (a • p + b • q) = a • planeRot e θ p + b • planeRot e θ q := by
    funext j μ
    refine Fin.cases ?_ (fun s => ?_) μ <;> simp [planeRot, Fin.sum_univ_three] <;> ring
  change planeRot e θ _ ∈ tube n
  rw [l]
  exact tube_convex hp hq ha hb hab

theorem swap_convex (σ : Equiv.Perm (Fin n)) : Convex ℝ {p : Fin n → Fin 4 → ℂ | p ∘ σ ∈ tube n} :=
  fun _ hp _ hq _ _ ha hb hab => tube_convex (k := n) hp hq ha hb hab

theorem comp_diff (σ : Equiv.Perm (Fin n)) : Differentiable ℂ fun p : Fin n → Fin 4 → ℂ => p ∘ σ :=
  differentiable_pi.mpr fun j => differentiable_apply (σ j)

/-- Euclidean points in the tube are ordered in time. -/
theorem ordered {x : Fin n → E4} (h : euclid x ∈ tube n) : ∀ i j, i < j → x i 0 < x j 0 := by
  have nb (a b : Fin n) (ab : a.val + 1 = b.val) : x a 0 < x b 0 := by simpa [euclid] using (h a b ab).1
  intro i j ij
  obtain ⟨d, hd⟩ : ∃ d, i.val + 1 + d = j.val := ⟨j.val - (i.val + 1), by have := Fin.lt_def.mp ij; omega⟩
  induction d generalizing j with
  | zero => exact nb i j hd
  | succ d ih =>
    let l : Fin n := ⟨i.val + 1 + d, by omega⟩
    exact (ih l (Fin.lt_def.mpr (by simp [l]; omega)) rfl).trans (nb l j (by simp [l]; omega))

theorem mem_of_time {z : Fin n → Fin 4 → ℂ} (r : ∀ a (s : Fin 3), (z a s.succ).im = 0)
    (t : ∀ a b : Fin n, a.val + 1 = b.val → (z a 0).im < (z b 0).im) : z ∈ tube n := by
  intro a b ab
  have := t a b ab
  simp only [Complex.sub_im, r, sub_zero]
  exact ⟨by linarith, by simpa using pow_pos (sub_pos.mpr this) 2⟩

theorem rot_time (x : Fin n → E4) (a : Fin n) :
    (planeRot e θ (euclid x) a 0).im = Real.cos θ * x a 0 + Real.sin θ * ∑ s : Fin 3, e s * x a s.succ := by
  simp [planeRot, euclid, Fin.sum_univ_three, Fin.succ_ne_zero, -Complex.ofReal_sin, -Complex.ofReal_cos]

theorem rot_space (x : Fin n → E4) (a : Fin n) (s : Fin 3) : (planeRot e θ (euclid x) a s.succ).im = 0 := by
  simp [planeRot, euclid, Fin.sum_univ_three, Fin.succ_ne_zero, -Complex.ofReal_sin, -Complex.ofReal_cos]

/-- Points at the times `t` and at the positions `l e`. -/
def line (e : Fin 3 → ℝ) (t l : Fin n → ℝ) (a : Fin n) : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Fin.cons (t a) fun s => l a * e s)

theorem line_mem (he : ∑ s, e s ^ 2 = 1) (t l : Fin n → ℝ)
    (h : ∀ a b : Fin n, a.val + 1 = b.val → Real.cos θ * t a + Real.sin θ * l a < Real.cos θ * t b + Real.sin θ * l b) :
    planeRot e θ (euclid (line e t l)) ∈ tube n := by
  refine mem_of_time (rot_space _) fun a b ab => ?_
  have q (a : Fin n) : ∑ s : Fin 3, e s * line e t l a s.succ = l a := by
    calc _ = l a * ∑ s, e s ^ 2 := by simp only [line, WithLp.equiv_symm_apply, WithLp.ofLp_toLp, Fin.cons_succ, Finset.mul_sum]; congr 1; funext s; ring
      _ = l a := by rw [he, mul_one]
  rw [rot_time, rot_time, q, q]
  simpa [line] using h a b ab

theorem _root_.Recon.wedgeExchange_of (hU : EuclidUnique) (hR : PlaneRotation) : WedgeExchange Label := by
  intro S G o ax n W dW hW i j ij V s st e he C hC sub
  obtain ⟨θ, t0, t1, hθ⟩ := angle he ij hC sub
  obtain ⟨A, B, uA, uB, rot⟩ := hR e he θ
  have sp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith)
  have cp : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  let V' : Fin n → Label := fun j => o.rot (A, B) (V j)
  let N : Set (Fin n → Fin 4 → ℂ) := {p | planeRot e θ p ∈ tube n}
  have oN : IsOpen N := tube_open.preimage rot_diff.continuous
  have dE : DifferentiableOn ℂ (fun p => W V' (planeRot e θ p)) N := (dW V').comp rot_diff.differentiableOn fun _ h => h
  -- the value at Euclidean points
  have val (y : Fin n → E4) (hy : euclid y ∈ N) (inj : Function.Injective y) : W V' (planeRot e θ (euclid y)) = G n y V := by
    obtain ⟨x', h1, h2⟩ := rot n y
    have m : euclid x' ∈ tube n := by rw [h2]; exact hy
    rw [← h2, hW V' x' (ordered m)]
    exact ax.rot.covariant n A B uA uB y x' inj h1 V
  refine ⟨N, oN, fun p hp => hθ p hp, _, dE.continuousOn, fun p hp ht => ?_, fun p hp ht => ?_⟩
  · -- the first order
    have x0 : euclid (line e (fun a : Fin n => (a.val : ℝ)) 0) ∈ N ∩ tube n := by
      refine ⟨line_mem he _ _ fun a b ab => ?_, mem_of_time (fun a s => by simp [euclid, Fin.succ_ne_zero]) fun a b ab => ?_⟩
      · have : (a.val : ℝ) < b.val := by exact_mod_cast (by omega : a.val < b.val)
        simpa using mul_lt_mul_of_pos_left this cp
      · simpa [euclid, line] using (by omega : a.val < b.val)
    refine hU n (N ∩ tube n) (oN.inter tube_open) (rot_convex.inter tube_convex) _ (W V) (dE.mono Set.inter_subset_left)
      ((dW V).mono Set.inter_subset_right) _ x0 ?_ ⟨hp, ht⟩
    filter_upwards [euclid_continuous.continuousAt.preimage_mem_nhds ((oN.inter tube_open).mem_nhds x0)] with y hy
    have oy := ordered hy.2
    rw [val y hy.1 (later_inj oy), hW V y oy]
  · -- the other order
    let σ := Equiv.swap i j
    let g : (Fin n → Fin 4 → ℂ) → ℂ := fun p => s * W (V ∘ σ) (p ∘ σ)
    let M : Set (Fin n → Fin 4 → ℂ) := {p | p ∘ σ ∈ tube n}
    have oM : IsOpen M := tube_open.preimage (comp_diff σ).continuous
    let L : ℝ := 2 / Real.sin θ
    let x : Fin n → E4 := line e (fun a => ((σ a).val : ℝ)) fun a => if a.val ≤ i.val then 0 else L
    have x0 : euclid x ∈ N ∩ M := by
      constructor
      · refine line_mem he _ _ fun a b ab => ?_
        have c1 := Real.cos_le_one θ
        by_cases ai : a = i
        · subst ai
          obtain rfl : b = j := Fin.ext (by omega)
          have e1 : Real.sin θ * L = 2 := by simp only [L]; field_simp
          have : (b.val : ℝ) = a.val + 1 := by exact_mod_cast ij.symm
          simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right, le_refl, if_true, if_neg (show ¬ b.val ≤ a.val by omega), e1, this]
          nlinarith
        · have ts : (σ a).val < (σ b).val := by
            simp only [σ, Equiv.swap_apply_def, Fin.ext_iff] at ai ⊢
            split_ifs <;> omega
          have ts' : ((σ a).val : ℝ) < (σ b).val := by exact_mod_cast ts
          have ls : (if a.val ≤ i.val then 0 else L) ≤ if b.val ≤ i.val then 0 else L := by
            have L0 : 0 ≤ L := by positivity
            rw [Fin.ext_iff] at ai
            split_ifs <;> first | omega | simp [L0]
          have := mul_lt_mul_of_pos_left ts' cp
          have := mul_le_mul_of_nonneg_left ls sp.le
          linarith
      · refine mem_of_time (fun a s => by simp [euclid, Fin.succ_ne_zero]) fun a b ab => ?_
        have : (a.val : ℝ) < b.val := by exact_mod_cast (by omega : a.val < b.val)
        simpa [euclid, x, line, σ] using this
    refine hU n (N ∩ M) (oN.inter oM) (rot_convex.inter (swap_convex σ)) _ g (dE.mono Set.inter_subset_left)
      (((dW _).comp (comp_diff σ).differentiableOn fun _ h => h.2).const_mul s) x x0 ?_ ⟨hp, ht⟩
    filter_upwards [euclid_continuous.continuousAt.preimage_mem_nhds ((oN.inter oM).mem_nhds x0)] with y hy
    have oy : ∀ a b, a < b → (y ∘ σ) a 0 < (y ∘ σ) b 0 := ordered (x := y ∘ σ) hy.2
    have iy : Function.Injective y := by
      have := (later_inj oy).comp σ.symm.injective
      simpa [Function.comp_assoc] using this
    rw [val y hy.1 iy]
    change _ = s * W (V ∘ σ) (euclid (y ∘ σ))
    rw [hW _ _ oy]
    rcases st with ⟨h, rfl⟩ | ⟨h, h', rfl⟩
    · rw [one_mul, ax.points.even n i j ij V y iy h]
    · rw [ax.points.odd n i j ij V y iy h h']; ring

end Recon.Wedge
