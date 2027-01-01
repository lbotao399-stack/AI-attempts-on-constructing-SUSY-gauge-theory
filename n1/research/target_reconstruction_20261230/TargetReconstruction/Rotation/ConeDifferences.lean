import TargetReconstruction.Rotation.ConeKernel

/-! # Centered differences for a positive translation kernel -/

namespace TargetReconstruction.Rotation.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

def diff (g : ℝ → ℂ) (t : ℝ) : ℂ := g t + g (-t) - 2 * g 0

def lap (F : Space → ℂ) (t : ℝ) : ℂ := ∑ μ, diff (fun u => F (u • axis μ)) t

private lemma double (F : Space → ℂ) (μ : Fin 4) (t : ℝ)
    (p : ∀ (a : Fin 3 → Space), (∀ i, -|t| ≤ a i 3) →
      0 ≤ (∑ i, ∑ j, conj (![1,-2,1] i : ℂ) * ![1,-2,1] j * F (a j - flip (a i))).re) :
    4 * (diff (fun u => F (u • axis μ)) t).re ≤
      (diff (fun u => F (u • axis μ)) (2*t)).re := by
  let z := t • axis μ
  have b : |z 3| ≤ |t| := by
    by_cases e : μ = 3
    · simp [z,e]
    · simp [z,axis,Ne.symm e]
  have q := p ![z, 0, -z] (by
    intro i; fin_cases i <;> simp <;> linarith [(abs_le.mp b).1, (abs_le.mp b).2, abs_nonneg t])
  have e : flip z = z ∨ flip z = -z := by
    by_cases e : μ = 3
    · right; simp [z,e]
    · left; simp [z,flip_space e]
  have dz : (2*t) • axis μ = z + z := by rw [mul_smul,two_smul]
  rcases e with e | e <;>
    simp [diff, Fin.sum_univ_succ, e, dz, show t • axis μ = z from rfl, sub_eq_add_neg,
      -neg_add_rev, ← neg_add, Complex.add_re, Complex.mul_re] at q ⊢ <;> linarith

private lemma diff_lift (D : ℝ → ℝ) (d : 0 ≤ deriv (deriv D) 0)
    (d0 : deriv D 0 = 0) (c : ContDiffAt ℝ 2 D 0) (z : D 0 = 0)
    {t : ℝ} (ht : 0 < t) (h : ∀ u, 0 ≤ u → u ≤ t → 4 * D u ≤ D (2*u)) :
    0 ≤ D t := by
  by_contra! l
  let ε := -D t / (2*t^2)
  have ep : 0 < ε := div_pos (neg_pos.mpr l) (by positivity)
  let A (u : ℝ) := D u + ε * u^2
  have da : deriv A =ᶠ[𝓝 0] fun u => deriv D u + ε * (2*u) := by
    filter_upwards [c.eventually (by norm_num)] with u cu
    simpa [A] using! (((cu.differentiableAt (by norm_num)).hasDerivAt).add
      (((hasDerivAt_id' u).pow 2).const_mul ε)).deriv
  have ha : IsLocalMin A 0 := by
    apply isLocalMin_of_deriv_deriv_pos
    · rw [da.deriv_eq]
      have cd : DifferentiableAt ℝ (deriv D) 0 :=
        (c.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
      rw [(cd.hasDerivAt.fun_add (((hasDerivAt_id' (0:ℝ)).const_mul 2).const_mul ε)).deriv]
      linarith
    · simp [da.eq_of_nhds, d0]
    · exact c.continuousAt.add (by fun_prop)
  let u (n : ℕ) := t * (1/2)^n
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (tendsto_const_nhds (x := t)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
  have neg (n : ℕ) : A (u n) < 0 := by
    induction n with
    | zero =>
      simp only [A,u,pow_zero,mul_one,ε]
      field_simp; linarith
    | succ n ih =>
      have e : 2 * u (n+1) = u n := by simp only [u,pow_succ]; ring
      have b := h (u (n+1)) (by unfold u; positivity)
        (mul_le_of_le_one_right ht.le (pow_le_one₀ (by norm_num) (by norm_num)))
      rw [← e] at ih
      dsimp [A] at ih ⊢
      linarith
  obtain ⟨n,hn⟩ := (hu.eventually ha).exists
  exact (neg n).not_ge (by simpa [A,z] using hn)

private lemma deriv_re {g : ℝ → ℂ} {t : ℝ} (h : DifferentiableAt ℝ g t) :
    deriv (fun u => (g u).re) t = (deriv g t).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv

private lemma second_re {g : ℝ → ℂ} (h : ContDiffAt ℝ 2 g 0) :
    deriv (deriv fun u => (g u).re) 0 = (iteratedDeriv 2 g 0).re := by
  have e : deriv (fun u => (g u).re) =ᶠ[𝓝 0] fun u => (deriv g u).re := by
    filter_upwards [h.eventually (by norm_num)] with u hu
    exact deriv_re (hu.differentiableAt (by norm_num))
  rw [e.deriv_eq, deriv_re ((h.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  simp [iteratedDeriv_succ]

lemma lift_lap (F : Space → ℂ) (c : ∀ μ, ContDiffAt ℝ 2 (fun u : ℝ => F (u • axis μ)) 0)
    (d : 0 ≤ (∑ μ, iteratedDeriv 2 (fun u : ℝ => F (u • axis μ)) 0).re)
    {t : ℝ} (ht : 0 < t)
    (p : ∀ (a : Fin 3 → Space), (∀ i, -t ≤ a i 3) →
      0 ≤ (∑ i, ∑ j, conj (![1,-2,1] i : ℂ) * ![1,-2,1] j * F (a j - flip (a i))).re) :
    0 ≤ (lap F t).re := by
  let g (μ : Fin 4) (u : ℝ) := F (u • axis μ)
  have cn (μ) : ContDiffAt ℝ 2 (fun u => g μ (-u)) 0 :=
    ContDiffAt.comp (f := fun u => -u) (g := g μ) 0 (by simpa using c μ) (by fun_prop)
  have cd (μ) : ContDiffAt ℝ 2 (diff (g μ)) 0 :=
    ((c μ).add (cn μ)).sub contDiffAt_const
  have cl : ContDiffAt ℝ 2 (lap F) 0 := ContDiffAt.sum fun μ _ => cd μ
  have D : ContDiffAt ℝ 2 (fun u => (lap F u).re) 0 := Complex.reCLM.contDiff.contDiffAt.comp 0 cl
  refine diff_lift (fun u => (lap F u).re) ?_ ?_ D ?_ ht ?_
  · rw [second_re cl]
    unfold lap
    rw [iteratedDeriv_fun_sum (n := 2) (fun μ _ => cd μ)]
    have e (μ) : iteratedDeriv 2 (diff (g μ)) 0 = 2 * iteratedDeriv 2 (g μ) 0 := by
      unfold diff
      rw [iteratedDeriv_fun_sub ((c μ).add (cn μ)) contDiffAt_const, iteratedDeriv_fun_add (c μ) (cn μ),
        iteratedDeriv_comp_neg]
      simp [iteratedDeriv_succ, two_mul, g]
    simp_rw [e]
    rw [← Finset.mul_sum]
    simpa [g] using d
  · have a := (D.differentiableAt (by norm_num)).hasDerivAt
    have b := a.scomp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp)
    have e : (fun u => (lap F (-u)).re) = (fun u => (lap F u).re) := by
      funext u; simp [lap,diff,add_comm]
    have z := b.deriv
    change deriv (fun u => (lap F (-u)).re) 0 = _ at z
    rw [e] at z
    simp at z
    linarith
  · simp [lap,diff,two_mul]
  · intro u hu b
    simp only [lap, Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun μ _ => double F μ u fun a ha => p a fun i =>
      le_trans (neg_le_neg (by rwa [abs_of_nonneg hu])) (ha i)

def test (f : Space → ℂ) {n : ℕ} (c : Fin n → ℂ) (a : Fin n → Space) (z : Space) :=
  ∑ i, ∑ j, conj (c i) * c j * f (a j - flip (a i) + z)

def FiniteLap (f : Space → ℂ) : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ n (c : Fin n → ℂ) (a : Fin n → Space),
    (∀ i, t ≤ a i 3) → 0 ≤ (lap (test f c a) t).re

lemma three {f : Space → ℂ} (p : Pos f) {n : ℕ} (c : Fin n → ℂ) (a : Fin n → Space)
    (b : Fin 3 → Space) (h : ∀ i j, 0 ≤ (a j + b i) 3) :
    0 ≤ (∑ i, ∑ j, conj (![1,-2,1] i : ℂ) * ![1,-2,1] j * test f c a (b j - flip (b i))).re := by
  let e := (Fintype.equivFin (Fin 3 × Fin n)).symm
  have q := p.pos _ (fun i => (![1,-2,1] (e i).1 : ℂ) * c (e i).2)
    (fun i => a (e i).2 + b (e i).1) (fun i => h _ _)
  convert q using 2
  simp only [Equiv.sum_comp e (fun i : Fin 3 × Fin n => ∑ j, conj ((![1,-2,1] i.1 : ℂ) * c i.2) *
    ((![1,-2,1] (e j).1 : ℂ) * c (e j).2) * f (a (e j).2 + b (e j).1 - flip (a i.2 + b i.1)))]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [test, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, map_mul, flip_add]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show a l + b j - (flip (a k) + flip (b i)) = a l - flip (a k) + (b j - flip (b i)) by abel]
  ring


lemma of_smooth {f : Space → ℂ} (p : Pos f)
    (sm : ContDiffOn ℝ ∞ f {a | 0 < a 3})
    (d : ∀ n (c : Fin n → ℂ) (a : Fin n → Space), (∀ i, 0 < a i 3) →
      0 ≤ (∑ i, ∑ j, conj (c i) * c j * ∑ μ, iteratedDeriv 2 (fun t : ℝ =>
        f (a j - flip (a i) + t • axis μ)) 0).re) : FiniteLap f := by
  intro t ht n c a ha
  have cg (μ : Fin 4) (i j : Fin n) : ContDiffAt ℝ 2
      (fun u : ℝ => f (a j - flip (a i) + u • axis μ)) 0 := by
    apply ContDiffAt.comp (g := f) (f := fun u : ℝ => a j - flip (a i) + u • axis μ)
    · apply ContDiffAt.of_le (sm.contDiffAt ?_) (by norm_cast)
      exact (isOpen_lt continuous_const (by fun_prop : Continuous fun x : Space => x 3)).mem_nhds
        (by simp; linarith [ha i, ha j])
    · fun_prop
  have cg' (μ i j) := (contDiffAt_const (c := conj (c i) * c j)).mul (cg μ i j)
  have cj (μ i) := ContDiffAt.sum (s := Finset.univ) fun j _ => cg' μ i j
  refine lift_lap (test f c a) (fun μ => ContDiffAt.sum fun i _ => cj μ i) ?_ ht ?_
  · convert d n c a (fun i => ht.trans_le (ha i)) using 2
    unfold test
    simp_rw [iteratedDeriv_fun_sum (n := 2) (fun i _ => cj _ i)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [iteratedDeriv_fun_sum (n := 2) (fun j _ => cg' _ i j)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => iteratedDeriv_const_mul _ (cg μ i j)
  · intro b hb
    exact three p c a b fun i j => by simp only [PiLp.add_apply]; linarith [ha j,hb i]

end
end TargetReconstruction.Rotation.Cone
