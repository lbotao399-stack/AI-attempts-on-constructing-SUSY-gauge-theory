import TargetReconstruction.Periodic.EnergyWords

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace Energy

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
variable {n m : ℕ}

/-- Matrix element between two words in the past. -/
def ip (G : Points V) (o : Ops V) (i j : Pos V) : ℂ := value G (rf o i.1 ++ j.1)

/-- The reflection form on finite families of words. -/
def IP (G : Points V) (o : Ops V) (c : Fin n → ℂ) (d : Fin m → ℂ)
    (F : Fin n → Pos V) (K : Fin m → Pos V) : ℂ :=
  ∑ i, ∑ j, conj (c i) * d j * ip G o (F i) (K j)

theorem diag (h : ValueLaws o G) (c : Fin n → ℂ) (F : Fin n → Pos V) :
    ∃ r : ℝ, 0 ≤ r ∧ IP G o c c F F = r :=
  h.positive n c (fun i => (F i).1) (fun i => rf o (F i).1) (fun i => (F i).2) fun _ => reflected_rf o _

theorem nonneg (h : ValueLaws o G) (c : Fin n → ℂ) (F : Fin n → Pos V) :
    0 ≤ (IP G o c c F F).re := by
  obtain ⟨r, hr, eq⟩ := diag h c F
  rw [eq]; exact hr

theorem block (G : Points V) (o : Ops V) (c : Fin n → ℂ) (d : Fin m → ℂ)
    (F : Fin n → Pos V) (K : Fin m → Pos V) (z : ℂ) :
    let a := Fin.append c (fun j => z * d j)
    let U := Fin.append F K
    IP G o a a U U = IP G o c c F F + z * IP G o c d F K +
      conj z * IP G o d c K F + conj z * z * IP G o d d K K := by
  dsimp only [IP]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_add, Finset.sum_add_distrib,
    map_mul, Finset.mul_sum, ← add_assoc]
  congr 1
  · congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem quad {A D N : ℝ} (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 0 ≤ A - 2 * t * N + t ^ 2 * N * D) : N ≤ A * D := by
  rcases hD.eq_or_lt with e | e
  · subst D
    rw [mul_zero]
    by_contra! h0
    have := h ((A + 1) / (2 * N))
    rw [mul_zero, add_zero] at this
    field_simp at this
    linarith
  · have := h (1 / D)
    field_simp at this
    linarith

/-- The imaginary parts at 1 and i determine the opposite matrix element. -/
private theorem scalar_cs {A D : ℝ} {B C : ℂ} (hD : 0 ≤ D)
    (h : ∀ z : ℂ, ∃ r : ℝ, 0 ≤ r ∧ (A : ℂ) + z * B + conj z * C + conj z * z * D = r) :
    C = conj B ∧ ‖B‖ ^ 2 ≤ A * D := by
  obtain ⟨a, -, ha⟩ := h 1
  obtain ⟨b, -, hb⟩ := h I
  have ha' := congrArg Complex.im ha
  have hb' := congrArg Complex.im hb
  simp [Complex.mul_im] at ha' hb'
  have e : C = conj B := by
    apply Complex.ext <;> simp <;> linarith
  refine ⟨e, ?_⟩
  subst C
  refine quad hD fun t => ?_
  obtain ⟨r, hr, eq⟩ := h (-(t : ℂ) * conj B)
  have eq' : ((A - 2 * t * ‖B‖ ^ 2 + t ^ 2 * ‖B‖ ^ 2 * D : ℝ) : ℂ) = r := by
    rw [← eq, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_conj]
    push_cast
    rw [← Complex.mul_conj']
    ring
  rwa [Complex.ofReal_injective eq']

/-- Cauchy–Schwarz follows from positivity on the concatenated family. -/
theorem cs_pair (h : ValueLaws o G) (c : Fin n → ℂ) (d : Fin m → ℂ)
    (F : Fin n → Pos V) (K : Fin m → Pos V) :
    IP G o d c K F = conj (IP G o c d F K) ∧ ‖IP G o c d F K‖ ^ 2 ≤ (IP G o c c F F).re * (IP G o d d K K).re := by
  obtain ⟨A, -, ea⟩ := diag h c F
  obtain ⟨D, hD, ed⟩ := diag h d K
  rw [ea, ed, Complex.ofReal_re, Complex.ofReal_re]
  refine scalar_cs (C := IP G o d c K F) hD fun z => ?_
  have := diag h (Fin.append c (fun j => z * d j)) (Fin.append F K)
  rw [block, ea, ed] at this
  exact this

theorem grow {a : ℕ → ℝ} {D R : ℝ} (hR : 0 ≤ R) (h0 : 0 ≤ a 0) (h1 : 0 ≤ a 1) (hs : ∀ n, a n ^ 2 ≤ a 0 * a (2 * n)) (hb : ∀ n, a n ≤ D * R ^ n) :
    a 1 ≤ R * a 0 := by
  rcases h0.eq_or_lt with e | h0
  · have := hs 1; rw [← e, zero_mul] at this; rw [← e, mul_zero]; nlinarith
  by_contra hc
  push Not at hc
  have key : ∀ j, a 0 * (a 1 / a 0) ^ 2 ^ j ≤ a (2 ^ j) := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_one, mul_div_cancel₀ _ h0.ne']
    | succ j ih =>
      have h2 := hs (2 ^ j)
      have h3 : 0 ≤ a 0 * (a 1 / a 0) ^ 2 ^ j := by positivity
      have h4 := pow_le_pow_left₀ h3 ih 2
      have h5 := h4.trans h2
      rw [← pow_succ'] at h5
      rw [mul_pow, ← pow_mul, ← pow_succ, sq, mul_assoc] at h5
      exact le_of_mul_le_mul_left h5 h0
  rcases hR.eq_or_lt with e | hR
  · have := hb 1
    rw [← e, pow_one, mul_zero] at this
    rw [← e, zero_mul] at hc; linarith
  · have hq : 1 < a 1 / a 0 / R := by rw [lt_div_iff₀ hR, one_mul, lt_div_iff₀ h0]; exact hc
    have h2 : ∀ j, (a 1 / a 0 / R) ^ 2 ^ j ≤ D / a 0 := fun j => by
      rw [div_pow, div_le_div_iff₀ (by positivity) h0]
      have := (key j).trans (hb _); linarith
    have h3 := (tendsto_pow_atTop_atTop_of_one_lt hq).comp (tendsto_atTop_mono (fun n => (Nat.lt_two_pow_self (n := n)).le) tendsto_id)
    obtain ⟨j, hj⟩ := (h3.eventually_gt_atTop (D / a 0)).exists
    exact absurd (h2 j) (not_le.2 hj)

theorem ip_symm (h : ValueLaws o G) (i j : Pos V) : ip G o j i = conj (ip G o i j) := by
  simpa [IP] using (cs_pair h (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) (fun _ => i) (fun _ => j)).1

/-- A bound for powers of the product of a map with its adjoint gives a bound for the map. -/
theorem iterate (h : ValueLaws o G) (A P : Pos V → Pos V)
    (hA : ∀ i j, ip G o (A i) (A j) = ip G o i (P j)) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ i j, Grows R fun k => ip G o i (P^[k] j)) (c : Fin n → ℂ) (F : Fin n → Pos V) :
    (IP G o c c (A ∘ F) (A ∘ F)).re ≤ R * (IP G o c c F F).re := by
  have sym : ∀ i j, ip G o (P i) j = ip G o i (P j) := fun i j => by
    rw [ip_symm h j, ← hA, ← hA, ← ip_symm h]
  have step (k : ℕ) (i j : Pos V) : ip G o (P^[k] i) j = ip G o i (P^[k] j) := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', sym, ih, Function.iterate_succ_apply]
  let U := fun k => P^[k] ∘ F
  have eq1 : IP G o c c (A ∘ F) (A ∘ F) = IP G o c c F (U 1) := by
    unfold IP
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ (hA (F i) (F j))
  have eq2 (k : ℕ) : IP G o c c (U k) (U k) = IP G o c c F (U (2*k)) := by
    unfold IP
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    simp only [U, Function.comp_apply, step, two_mul, Function.iterate_add_apply]
  unfold Grows at hb
  choose D hD using hb
  rw [eq1]
  refine grow (a := fun k => (IP G o c c F (U k)).re)
    (D := ∑ i, ∑ j, ‖c i‖ * ‖c j‖ * D (F i) (F j)) hR (nonneg h c F) ?_ ?_ ?_
  · rw [← eq1]; exact nonneg h _ _
  · intro k
    rw [← eq2, ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans (cs_pair h c c F (U k)).2
  · intro k
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc (‖c i‖ * ‖c j‖)]
    exact mul_le_mul_of_nonneg_left (hD (F i) (F j) k) (by positivity)

end Energy
end
end TargetReconstruction.Periodic
