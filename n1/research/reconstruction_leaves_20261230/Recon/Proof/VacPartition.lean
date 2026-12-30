import Recon.Stmt.Vacuum
/-! The node `Partition`: a bump `σ(t+1) - σ(t)` with a smooth step `σ`, whose sum over integer translates telescopes. -/

noncomputable section
open scoped ComplexConjugate
open MeasureTheory Function GoT GoT.Theory

namespace Recon.Vac
namespace Par

/-- The bump on the line. -/
def bump (t : ℝ) : ℝ := Real.smoothTransition (t + 1) - Real.smoothTransition t

theorem bump_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub Real.smoothTransition.contDiff

theorem bump_out {t : ℝ} (h : 1 < |t|) : bump t = 0 := by
  rcases lt_abs.1 h with h | h
  · simp [bump, Real.smoothTransition.one_of_one_le h.le, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t + 1)]
  · simp [bump, Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0), Real.smoothTransition.zero_of_nonpos (by linarith : t + 1 ≤ 0)]

theorem tele (n : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, bump (t - k) = Real.smoothTransition (t + n + 1) - Real.smoothTransition (t - n) := by
  induction n with
  | zero => simp [bump]
  | succ n ih =>
    have e : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) = insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) (Finset.Icc (-(n : ℤ)) n)) := by
      ext z; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [e, Finset.sum_insert, Finset.sum_insert, ih]
    · simp only [bump]; push_cast
      rw [show t - ((n : ℝ) + 1) + 1 = t - n by ring, show t - -((n : ℝ) + 1) + 1 = t + (n + 1) + 1 by ring,
        show t - -((n : ℝ) + 1) = t + n + 1 by ring]
      ring
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

theorem tele_one {n : ℕ} {t : ℝ} (h : |t| ≤ n) : ∑ k ∈ Finset.Icc (-(n : ℤ)) n, bump (t - k) = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [tele, Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- The time factor. -/
def unit : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

def eta : ℝ → ℝ := unit.normed volume

theorem eta_supp : tsupport eta ⊆ Set.Icc (-1) 1 := by
  rw [eta, unit.tsupport_normed_eq, Real.closedBall_eq_Icc]; simp [unit]

theorem eta_out {t : ℝ} (h : 1 < |t|) : eta t = 0 := image_eq_zero_of_nmem_tsupport fun m => h.not_le (abs_le.2 (eta_supp m))

def raw (x : E4) : ℝ := eta (x 0) * ∏ i : Fin 3, bump (x i.succ)

theorem raw_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => (raw x : ℂ) := by
  have co (i : Fin 4) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : E4 => x i := (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).contDiff
  exact Complex.ofRealCLM.contDiff.comp ((unit.contDiff_normed.comp (co 0)).mul (contDiff_prod fun i _ => bump_smooth.comp (co i.succ)))

theorem raw_compact : HasCompactSupport fun x => (raw x : ℂ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) 2) fun x hx => ?_
  have hx : raw x ≠ 0 := fun h => hx (by simp [h])
  have h0 : |x 0| ≤ 1 := not_lt.1 fun h => hx (by simp [raw, eta_out h])
  have hi (i : Fin 3) : |x i.succ| ≤ 1 := not_lt.1 fun h => hx (by rw [raw, Finset.prod_eq_zero (Finset.mem_univ i) (bump_out h), mul_zero])
  have sq {t : ℝ} (h : |t| ≤ 1) : ‖t‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_three]
  linarith [sq h0, sq (hi 0), sq (hi 1), sq (hi 2)]

def g : Test := raw_compact.toSchwartzMap raw_smooth

theorem g_apply (x : E4) : g x = (raw x : ℂ) := rfl

theorem sum_apply (n : ℕ) (x : E4) :
    (∑ k ∈ box n, Deriv.tr (pt k) g) x = ((eta (x 0) * ∏ i : Fin 3, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, bump (x i.succ - k) : ℝ) : ℂ) := by
  have h : (∑ k ∈ box n, Deriv.tr (pt k) g) x = ∑ k ∈ box n, (Deriv.tr (pt k) g) x := by
    induction box n using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SchwartzMap.add_apply, ih]
  have e (k) : (Deriv.tr (pt k) g) x = ((eta (x 0) * ∏ i : Fin 3, bump (x i.succ - k i) : ℝ) : ℂ) := by
    simp only [Deriv.tr, SchwartzMap.compSubConstCLM_apply]
    rw [g_apply, raw]; simp [pt]
  rw [h, Finset.prod_univ_sum, Finset.mul_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ => e k

theorem tr_compact (y : E4) : HasCompactSupport (Deriv.tr y g) := by
  have : (Deriv.tr y g : E4 → ℂ) = g ∘ (Homeomorph.addRight (-y)) := by ext x; simp [Deriv.tr, sub_eq_add_neg]
  rw [this]; exact raw_compact.comp_homeomorph _

theorem sum_compact (s : Finset (Fin 3 → ℤ)) : HasCompactSupport (∑ k ∈ s, Deriv.tr (pt k) g : Test) := by
  induction s using Finset.induction_on with
  | empty => simpa using (HasCompactSupport.zero : HasCompactSupport (0 : E4 → ℂ))
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (tr_compact _).add ih

end Par
open Par

/-- **`Partition`**, with `b = 0`. -/
theorem partition : Partition := by
  refine ⟨g, 0, raw_compact, fun x => by rw [g_apply, Complex.conj_ofReal], fun n r r0 hr => ?_⟩
  refine ⟨sum_compact _, eta, fun y => ∏ i : Fin 3, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, bump (y i - k),
    fun x => sum_apply n x, eta_supp, unit.integral_normed, fun y hy => ?_⟩
  refine Finset.prod_eq_one fun i _ => tele_one ?_
  have h : y i ^ 2 ≤ r ^ 2 := (Finset.single_le_sum (f := fun k => y k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans hy
  exact (abs_le_of_sq_le_sq h r0).trans (by simpa using hr)

example : Partition := partition

end Recon.Vac
