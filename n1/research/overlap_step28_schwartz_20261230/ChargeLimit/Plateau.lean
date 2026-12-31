import ChargeLimit.Current

/-! Exact stability at finite radii from conservation and locality.
No convergence of a fixed-clock charge acting on the vacuum is used here. -/
noncomputable section
open Paper Filter
namespace ChargeLimit.Physical

lemma space_le (x : X) : ‖space x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  exact fun i => PiLp.norm_apply_le x i.castSucc

lemma time_le (x : X) : |x 3| ≤ ‖x‖ :=
  (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le x 3)

lemma lorentz_neg {x : X} (h : |x 3| < ‖space x‖) : lorentzForm x x < 0 := by
  have hn : ¬ ‖space x‖ ≤ |x 3| := not_le.mpr h
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)] at hn
  obtain ⟨i,hi⟩ := not_forall.mp hn
  rw [space_apply,Real.norm_eq_abs] at hi
  have hs : (x 3)^2 < (x i.castSucc)^2 := by
    rw [← sq_abs,← sq_abs (x i.castSucc)]
    exact pow_lt_pow_left₀ (lt_of_not_ge hi) (abs_nonneg _) (by decide)
  rw [lorentzForm_at,sub_neg]
  exact hs.trans_le (Finset.single_le_sum (f:=fun j : Fin 3 => x j.castSucc ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem Outside.spacelike {L U r : ℝ} {f g : Test} (hf : Outside L U f)
    (hg : Within 0 r g) (h : U + 2*r < L) :
    ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, lorentzForm (x-y) (x-y) < 0 := by
  intro x hx y hy
  have hb : ‖y‖ ≤ r := by simpa using hg _ hy
  have ht : |(x-y) 3| ≤ U + r := by
    rw [PiLp.sub_apply,← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add
      (by rw [Real.norm_eq_abs]; exact (hf x hx).2) ((PiLp.norm_apply_le _ _).trans hb))
  apply lorentz_neg (x:=x-y)
  rw [map_sub]
  linarith [(hf x hx).1,(space_le y).trans hb,norm_sub_norm_le (space x) (space y)]

variable {T : QuantumTheory}

theorem OddForm.separated_swap {F : Test → Op T} (hF : OddForm T F) (W : Kinematics T)
    (l : Paper.Field) {f g : Test}
    (hf : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, lorentzForm (x-y) (x-y) < 0) :
    Swap true (parity l) (F f) (T.field l g) := by
  induction hF generalizing f with
  | zero => exact Swap.zero _ _ _
  | field m hp =>
    apply LinearMap.ext
    intro u
    have hc := W.local_ m l f g hf u
    cases m <;> cases l <;> simp [parity] at hp <;>
      simpa [Module.End.mul_apply,Paper.Field.fermionic,parity,sign] using hc
  | add _ _ ih ik => exact (ih hf).add (ik hf)
  | smul z _ ih => exact (ih hf).smul z
  | conj _ ih => exact ih (by rwa [mirror_support])

theorem OddForm.shell_swap {F : Test → Op T} (hF : OddForm T F) (W : Kinematics T)
    (l : Paper.Field) {L U r : ℝ} {f g : Test} (hf : Outside L U f)
    (hg : Within 0 r g) (h : U + 2*r < L) :
    Swap true (parity l) (F f) (T.field l g) :=
  hF.separated_swap W l (hf.spacelike hg h)

theorem Swap.sum {p q : Bool} {B : Op T} {ι : Type*} (s : Finset ι) {F : ι → Op T}
    (h : ∀ i ∈ s, Swap p q (F i) B) : Swap p q (∑ i ∈ s, F i) B := by
  unfold Swap at *
  rw [Finset.sum_mul,Finset.mul_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl h

theorem Swap.of_sub {p : Bool} {A B P : Op T} (h : Swap true p (A-B) P)
    (u : T.domain) : bracket A P (sign p) u = bracket B P (sign p) u := by
  have he := congrArg (fun L : Op T => L u) h
  simp only [Bool.true_and,Module.End.mul_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,map_sub,smul_sub] at he
  simp only [bracket]
  rw [sub_eq_sub_iff_add_eq_add] at he ⊢
  exact he.trans (add_comm ..)

namespace Current
variable (K : Current T) (W : Kinematics T)
include W

theorem diff_shell (h g : Profile) (i j : ℕ) (F : Test) :
    K.J h i - K.J g j =
      ∑ μ, K.S μ (timeSlice μ (h i - g j) - partialTest F μ) := by
  simp_rw [fun μ => (K.odd μ).sub W (timeSlice μ (h i - g j)) (partialTest F μ)]
  rw [Finset.sum_sub_distrib,K.div,sub_zero,Finset.sum_eq_single 3]
  · simp [timeSlice,(K.odd 3).sub W,J]
  · intro μ _ hm
    rw [timeSlice,if_neg hm,(K.odd μ).at_zero W]
  · simp

/-- Cutoff independence on a single compactly supported field. Only
the radius matters. The constant has no dependence on the test within
the ball, the number of other insertions or the external vector. -/
theorem plateau (h g : Profile) :
    ∃ C : ℝ, ∀ (r : ℝ), 1 ≤ r → ∀ i j : ℕ, C*r ≤ length i → C*r ≤ length j →
    ∀ (l : Paper.Field) (f : Test), Within 0 r f → ∀ u : T.domain,
      bracket (K.J h i) (T.field l f) (sign (parity l)) u =
      bracket (K.J g j) (T.field l f) (sign (parity l)) u := by
  obtain ⟨U,δ,hU,hδ,hs⟩ := shell_decomposition h g
  refine ⟨(U+3)/δ,?_⟩
  intro r hr i j hi hj l f hf u
  obtain ⟨F,hF⟩ := hs i j
  have he : U + 2*r < δ * min (length i) (length j) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (le_min hi hj) hδ.le)
    rw [← mul_assoc,mul_div_cancel₀ _ hδ.ne']
    nlinarith
  apply Swap.of_sub
  rw [K.diff_shell W h g i j F]
  exact Swap.sum _ fun μ _ => (K.odd μ).shell_swap W l (hF μ) hf he

theorem stable_field (l : Paper.Field) (f : Test) :
    Stable K.J (fun n => T.field l (cut n f)) (sign (parity l)) := by
  apply stable_of_plateau
  intro h g
  obtain ⟨C,hC⟩ := K.plateau W h g
  refine ⟨C*2,?_⟩
  intro n i j hi hj
  rw [mul_assoc] at hi hj
  exact hC _ (by linarith [radius_one n]) i j hi hj l _ (Within.cut n f)

theorem stable (w : Word) :
    Stable K.J (fun n => product T (truncate n w)) (sign (grade w)) := by
  induction w with
  | nil => exact Stable.one _
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    rw [grade,sign_xor]
    exact (K.stable_field W l f).mul ih

end Current
end ChargeLimit.Physical
