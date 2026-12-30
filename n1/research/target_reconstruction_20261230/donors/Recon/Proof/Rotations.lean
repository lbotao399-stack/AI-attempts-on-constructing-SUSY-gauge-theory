import Recon.Stmt.Swap

/-! # Points and rotations: the nodes `EuclidUnique`, `PlaneRotation` and `BoostGeometry` -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon.Plane

variable {k : ℕ}

/-- Uniqueness on one complex line. -/
theorem on_line {N : Set (Fin k → Fin 4 → ℂ)} (oN : IsOpen N) (cN : Convex ℝ N) {D : (Fin k → Fin 4 → ℂ) → ℂ} (hD : DifferentiableOn ℂ D N)
    (p q : Fin k → Fin 4 → ℂ) (h0 : p ∈ N) (c : ℂ) (hc : p + c • q ∈ N) (h : ∀ᶠ t : ℝ in 𝓝 0, D (p + (t : ℂ) • q) = 0) : D (p + c • q) = 0 := by
  let l (w : ℂ) : Fin k → Fin 4 → ℂ := p + w • q
  have ld : Differentiable ℂ l := (differentiable_const _).add (differentiable_id.smul_const q)
  have Uo : IsOpen (l ⁻¹' N) := oN.preimage ld.continuous
  have Uc : Convex ℝ (l ⁻¹' N) := by
    intro u hu v hv a b ha hb hab
    have e : l (a • u + b • v) = a • l u + b • l v := by
      have : p = a • p + b • p := by rw [← add_smul, hab, one_smul]
      funext j μ
      have := congrFun (congrFun this j) μ
      simp only [l, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul] at this ⊢
      linear_combination this
    change l _ ∈ N
    rw [e]; exact cN hu hv ha hb hab
  have m0 : (0 : ℂ) ∈ l ⁻¹' N := by simpa [l] using h0
  have an : DifferentiableOn ℂ (D ∘ l) (l ⁻¹' N) := hD.comp ld.differentiableOn fun w hw => hw
  have t : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n h => ?_⟩
    · simpa only [Complex.ofReal_zero, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    · have k : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact k.ne' (Complex.ofReal_eq_zero.mp h)
  exact (an.analyticOnNhd Uo).eqOn_zero_of_preconnected_of_frequently_eq_zero Uc.isPreconnected m0
    (t.frequently (tendsto_one_div_add_atTop_nhds_zero_nat.eventually h).frequently) (show c ∈ l ⁻¹' N from hc)

theorem euclid_cont : Continuous (euclid : (Fin k → E4) → _) := by
  refine continuous_pi fun j => continuous_pi fun μ => ?_
  by_cases h : μ = 0
  · simp only [euclid, h, if_true]; fun_prop
  · simp only [euclid, h, if_false]; fun_prop

theorem _root_.Recon.euclidUnique : EuclidUnique := by
  intro k N oN cN f g hf hg x hx h
  let D : (Fin k → Fin 4 → ℂ) → ℂ := fun z => f z - g z
  have hD : DifferentiableOn ℂ D N := hf.sub hg
  obtain ⟨O, hO, oO, xO⟩ := eventually_nhds_iff.mp h
  -- the Euclidean parts of `z - euclid x`
  let u (z : Fin k → Fin 4 → ℂ) : Fin k → E4 := fun j => (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => if μ = 0 then (z j μ).im else (z j μ).re
  let v (z : Fin k → Fin 4 → ℂ) : Fin k → E4 := fun j => (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
    if μ = 0 then -(z j μ).re else (z j μ).im
  have cu : Continuous u := by
    refine continuous_pi fun j => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun μ => ?_)
    split_ifs <;> fun_prop
  have uv (z) : euclid (u z) + I • euclid (v z) = z := by
    funext j μ
    by_cases h : μ = 0 <;> apply Complex.ext <;> simp [u, v, euclid, h]
  have ux : u (euclid x) = x := by
    funext j; ext μ
    by_cases h : μ = 0
    · subst h; simp [u, euclid]
    · simp [u, euclid, h]
  have near : ∀ᶠ z in 𝓝 (euclid x), D z = 0 := by
    have a : ∀ᶠ z in 𝓝 (euclid x), u z ∈ O := cu.continuousAt.eventually_mem (oO.mem_nhds (by rw [ux]; exact xO))
    have b : ∀ᶠ z in 𝓝 (euclid x), euclid (u z) ∈ N :=
      (euclid_cont.comp cu).continuousAt.eventually_mem (oN.mem_nhds (by change euclid (u _) ∈ N; rw [ux]; exact hx))
    filter_upwards [a, b, oN.mem_nhds hx] with z ha hb hz
    have := on_line oN cN hD (euclid (u z)) (euclid (v z)) hb I (by rw [uv]; exact hz) (by
      have c : Continuous fun t : ℝ => u z + t • v z := by fun_prop
      filter_upwards [c.continuousAt.eventually_mem (oO.mem_nhds (show u z + (0 : ℝ) • v z ∈ O by simpa using ha))] with t ht
      have e : euclid (u z) + (t : ℂ) • euclid (v z) = euclid (u z + t • v z) := by
        funext j μ
        by_cases h : μ = 0 <;> simp [euclid, h]; ring
      rw [e]; exact sub_eq_zero.mpr (hO _ ht))
    rwa [uv] at this
  intro z hz
  have := on_line oN cN hD (euclid x) (z - euclid x) hx 1 (by simpa using hz) (by
    have c : Continuous fun t : ℝ => euclid x + (t : ℂ) • (z - euclid x) := by fun_prop
    exact (c.tendsto' 0 _ (by simp)).eventually near)
  exact sub_eq_zero.mp (by simpa [D] using this)

theorem s1 : (Fin.succ (0 : Fin 3)) = (1 : Fin 4) := rfl

theorem s2 : (Fin.succ (1 : Fin 3)) = (2 : Fin 4) := rfl

theorem s3 : (Fin.succ (2 : Fin 3)) = (3 : Fin 4) := rfl

theorem cons1 {α : Type} (a : α) (f : Fin 3 → α) : (Fin.cons a f : Fin 4 → α) 1 = f 0 := rfl

theorem cons2 {α : Type} (a : α) (f : Fin 3 → α) : (Fin.cons a f : Fin 4 → α) 2 = f 1 := rfl

theorem cons3 {α : Type} (a : α) (f : Fin 3 → α) : (Fin.cons a f : Fin 4 → α) 3 = f 2 := rfl

theorem euc_entries (y : E4) : euc y = !![(y 0 : ℂ) - I * y 3, -I * y 1 - y 2; -I * y 1 + y 2, y 0 + I * y 3] := by
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [euc, tm, pauli, Fin.sum_univ_four, Matrix.sum_apply]

/-- The rotated point, real form. -/
def turn (e : Fin 3 → ℝ) (θ : ℝ) (y : E4) : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm
  (Fin.cons (Real.cos θ * y 0 + Real.sin θ * ∑ s : Fin 3, e s * y s.succ)
    fun s => y s.succ + ((Real.cos θ - 1) * ∑ s : Fin 3, e s * y s.succ - Real.sin θ * y 0) * e s)

/-- The matrix `cos(θ/2) + i sin(θ/2) e·σ`. -/
def half (e : Fin 3 → ℝ) (θ : ℝ) : M2 :=
  !![Real.cos (θ / 2) + I * Real.sin (θ / 2) * e 2, I * Real.sin (θ / 2) * (e 0 - I * e 1);
    I * Real.sin (θ / 2) * (e 0 + I * e 1), Real.cos (θ / 2) - I * Real.sin (θ / 2) * e 2]

theorem double (θ : ℝ) : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 ∧ Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  rw [← Real.cos_two_mul', ← Real.sin_two_mul]; ring_nf; simp

theorem euc_turn {e : Fin 3 → ℝ} (he : ∑ s, e s ^ 2 = 1) (θ : ℝ) (y : E4) : euc (turn e θ y) = half e θ * euc y * half e θ := by
  have cd := Real.cos_sq_add_sin_sq (θ / 2)
  rw [Fin.sum_univ_three] at he
  rw [euc_entries, euc_entries, half, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp only [turn, (double θ).1, (double θ).2, WithLp.equiv_symm_apply, WithLp.ofLp_toLp, Fin.cons_zero, cons1, cons2, cons3, Fin.sum_univ_three, s1, s2, s3]
  generalize Real.cos (θ / 2) = c at *
  generalize Real.sin (θ / 2) = d at *
  generalize y 0 = y0
  generalize y 1 = y1
  generalize y 2 = y2
  generalize y 3 = y3
  generalize e 0 = e0 at *
  generalize e 1 = e1 at *
  generalize e 2 = e2 at *
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [pow_two]
  · linear_combination (d ^ 2 * y0) * he
  · linear_combination (d ^ 2 * y3) * he + y3 * cd - e2 * (e0 * y1 + e1 * y2 + e2 * y3) * cd
  · linear_combination (d ^ 2 * y2) * he + y2 * cd - e1 * (e0 * y1 + e1 * y2 + e2 * y3) * cd
  · linear_combination (d ^ 2 * y1) * he + y1 * cd - e0 * (e0 * y1 + e1 * y2 + e2 * y3) * cd
  · linear_combination -(d ^ 2 * y2) * he - y2 * cd + e1 * (e0 * y1 + e1 * y2 + e2 * y3) * cd
  · linear_combination (d ^ 2 * y1) * he + y1 * cd - e0 * (e0 * y1 + e1 * y2 + e2 * y3) * cd
  · linear_combination (d ^ 2 * y0) * he
  · linear_combination -(d ^ 2 * y3) * he - y3 * cd + e2 * (e0 * y1 + e1 * y2 + e2 * y3) * cd

theorem euclid_turn (e : Fin 3 → ℝ) (θ : ℝ) {n : ℕ} (x : Fin n → E4) : euclid (fun j => turn e θ (x j)) = planeRot e θ (euclid x) := by
  funext j μ
  refine Fin.cases ?_ (fun s => ?_) μ
  · apply Complex.ext <;>
      simp [turn, euclid, planeRot, Fin.sum_univ_three, Fin.succ_ne_zero, -Complex.ofReal_sin, -Complex.ofReal_cos]
  · apply Complex.ext <;>
      simp [turn, euclid, planeRot, Fin.sum_univ_three, Fin.succ_ne_zero, -Complex.ofReal_sin, -Complex.ofReal_cos] <;>
      first | ring1 | (ring_nf; simp)

theorem half_unitary {e : Fin 3 → ℝ} (he : ∑ s, e s ^ 2 = 1) (θ : ℝ) : half e θ * (half e θ)ᴴ = 1 := by
  have cd := Real.cos_sq_add_sin_sq (θ / 2)
  rw [Fin.sum_univ_three] at he
  ext a b
  simp only [half]
  generalize Real.cos (θ / 2) = c at *
  generalize Real.sin (θ / 2) = d at *
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination cd + d ^ 2 * he

theorem _root_.Recon.planeRotation : PlaneRotation := by
  intro e he θ
  have cd := Real.cos_sq_add_sin_sq (θ / 2)
  have he' := he
  rw [Fin.sum_univ_three] at he
  have uM := half_unitary he' θ
  have dM : (half e θ).det = 1 := by
    rw [half, Matrix.det_fin_two_of]
    generalize Real.cos (θ / 2) = c at *
    generalize Real.sin (θ / 2) = d at *
    apply Complex.ext <;> simp <;> first | ring1 | linear_combination cd + d ^ 2 * he
  refine ⟨⟨half e θ, dM⟩, ⟨(half e θ)ᵀ, by rw [Matrix.det_transpose, dM]⟩, Matrix.mem_unitaryGroup_iff.mpr uM, ?_, fun n x =>
    ⟨fun j => turn e θ (x j), fun j => euc_turn he' θ (x j), euclid_turn e θ x⟩⟩
  refine Matrix.mem_unitaryGroup_iff'.mpr ?_
  have := congrArg Matrix.transpose uM
  rw [Matrix.transpose_mul, Matrix.transpose_one] at this
  exact this

/-! ## Boosts -/

theorem mink_entries (y : E4) : mink y = !![(y 0 : ℂ) + y 3, y 1 - I * y 2; y 1 + I * y 2, y 0 - y 3] := by
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [mink, pauli, Fin.sum_univ_four, Matrix.sum_apply, sub_eq_add_neg]

theorem boost0 (z : ℂ) : boost 0 z = !![Complex.cosh (z / 2), Complex.sinh (z / 2); Complex.sinh (z / 2), Complex.cosh (z / 2)] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [boost, pauli, s1]

theorem boost1 (z : ℂ) : boost 1 z = !![Complex.cosh (z / 2), -I * Complex.sinh (z / 2); I * Complex.sinh (z / 2), Complex.cosh (z / 2)] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [boost, pauli, s2, mul_comm]

theorem boost2 (z : ℂ) : boost 2 z = !![Complex.cosh (z / 2) + Complex.sinh (z / 2), 0; 0, Complex.cosh (z / 2) - Complex.sinh (z / 2)] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [boost, pauli, s3, sub_eq_add_neg]

theorem adj2 (a b c d : ℂ) : (!![a, b; c, d] : M2)ᴴ = !![conj a, conj c; conj b, conj d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem lorentz_boost (k : Fin 3) (t : ℝ) (B : SL2) (h : B.1 = boost k t) (x : E4) (μ : Fin 4) :
    lorentz B x μ = if μ = 0 then Real.cosh t * x 0 + Real.sinh t * x k.succ else
      if μ = k.succ then Real.sinh t * x 0 + Real.cosh t * x k.succ else x μ := by
  have e1 : Complex.cosh (t / 2) = (Real.cosh (t / 2) : ℂ) := by push_cast; rfl
  have e2 : Complex.sinh (t / 2) = (Real.sinh (t / 2) : ℂ) := by push_cast; rfl
  have cd := Real.cosh_sq (t / 2)
  have ct : Real.cosh t = Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2 := by
    rw [← Real.cosh_two_mul]; ring_nf
  have st : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
    rw [← Real.sinh_two_mul]; ring_nf
  change ((pauli μ * (B.1 * mink x * B.1ᴴ)).trace / 2).re = _
  rw [h, ct, st, mink_entries]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, boost0, boost1, boost2, e1, e2, adj2, Matrix.mul_fin_two] <;>
    generalize Real.cosh (t / 2) = c at * <;> generalize Real.sinh (t / 2) = d at * <;> fin_cases μ <;>
    simp [pauli, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, s1, s2, s3] <;>
    first | ring1 | (linear_combination x 1 * cd) | (linear_combination x 2 * cd) | (linear_combination x 3 * cd)

theorem euc_inj' {x y : E4} (h : euc x = euc y) : x = y := by
  rw [euc_entries, euc_entries] at h
  have a := congrFun (congrFun h 0) 0
  have b := congrFun (congrFun h 0) 1
  simp [Complex.ext_iff] at a b
  ext μ
  fin_cases μ <;> simp <;> linarith

theorem boost_half (k : Fin 3) (t : ℝ) : boost k (t * I) = half (fun s => if s = k then 1 else 0) t := by
  have e1 : Complex.cosh (t * I / 2) = (Real.cos (t / 2) : ℂ) := by
    rw [show (t : ℂ) * I / 2 = (t / 2 : ℝ) * I by push_cast; ring, Complex.cosh_mul_I]; push_cast; rfl
  have e2 : Complex.sinh (t * I / 2) = (Real.sin (t / 2) : ℂ) * I := by
    rw [show (t : ℂ) * I / 2 = (t / 2 : ℝ) * I by push_cast; ring, Complex.sinh_mul_I]; push_cast; rfl
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, boost0, boost1, boost2, e1, e2, half] <;>
    ext a b <;> fin_cases a <;> fin_cases b <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring_nf <;> simp

theorem _root_.Recon.boostGeometry : BoostGeometry := by
  intro k
  refine ⟨fun t B h n z => ?_, fun t n x x' h => ?_, fun s t n z => ?_⟩
  · funext j μ
    simp only [clor, lorentz_boost k t B h, cboost, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    split_ifs <;> apply Complex.ext <;> simp [-Complex.ofReal_cosh, -Complex.ofReal_sinh]
  · have he : ∑ s : Fin 3, (if s = k then (1 : ℝ) else 0) ^ 2 = 1 := by simp
    have q : x' = fun j => turn (fun s => if s = k then 1 else 0) t (x j) := by
      funext j
      refine euc_inj' ?_
      rw [h j, euc_turn he, boost_half]
    rw [q, euclid_turn]
    have pick (f : Fin 3 → ℂ) : ∑ s : Fin 3, ((if s = k then (1 : ℝ) else 0 : ℝ) : ℂ) * f s = f k := by
      fin_cases k <;> simp [Fin.sum_univ_three]
    funext j μ
    refine Fin.cases ?_ (fun s => ?_) μ
    · simp only [planeRot, pick]; simp [cboost, Complex.cosh_mul_I, Complex.sinh_mul_I]
    · by_cases sk : s = k
      · subst sk; simp only [planeRot, pick]; simp [cboost, Complex.cosh_mul_I, Complex.sinh_mul_I, Fin.succ_ne_zero]; ring
      · simp [planeRot, cboost, Fin.succ_ne_zero, sk]
  · funext j μ
    simp only [cboost, Complex.cosh_add, Complex.sinh_add, Fin.succ_ne_zero, if_true, if_false]
    split_ifs <;> ring

end Recon.Plane
