import TargetReconstruction.Rotation.ConeOperators
import TargetReconstruction.Rotation.ConeExponent

/-! # The finite-difference inequality on individual characters -/

namespace TargetReconstruction.Rotation.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

abbrev J : Finset (Fin 4) := Finset.univ.erase 3
variable {g : Space → ℂ}

lemma time_real (h : Char g) {t : ℝ} (ht : 0 ≤ t) :
    g (t • axis 3) = ((g (t • axis 3)).re : ℂ) ∧ 0 ≤ (g (t • axis 3)).re := by
  have e (v : ℝ) (hv : 0 ≤ v) : conj (g (v • axis 3)) = g (v • axis 3) := by
    rw [← h.adj _ (by simpa using hv)]
    simp
  refine ⟨(conj_eq_iff_re.mp (e t ht)).symm,?_⟩
  have a := h.add ((t/2) • axis 3) ((t/2) • axis 3) (by simp; positivity) (by simp; positivity)
  rw [← add_smul,add_halves] at a
  rw [a,mul_re]
  have q := congrArg Complex.im (e (t/2) (by positivity))
  simp only [conj_im] at q
  nlinarith [sq_nonneg (g ((t/2) • axis 3)).re]

lemma time_cases (h : Char g) :
    (∀ t : ℝ, 0 < t → g (t • axis 3) = 0) ∨
    ∃ E : ℝ, 0 ≤ E ∧ ∀ t, 0 ≤ t → g (t • axis 3) = (Real.exp (-(t*E)) : ℂ) := by
  let f (t : ℝ) := (g (t • axis 3)).re
  have p (t : ℝ) (ht : 0 ≤ t) : g (t • axis 3) = (f t : ℂ) := (time_real h ht).1
  have a (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : f (s+t) = f s * f t := by
    unfold f at *
    rw [add_smul,h.add _ _ (by simpa using hs) (by simpa using ht),p s hs,p t ht]
    simp
  rcases time_char f (by simp [f,h.zero]) (fun t ht =>
    ⟨(time_real h ht).2,(re_le_norm _).trans (h.bd _ (by simpa using ht))⟩) a with l|⟨E,e,r⟩
  · exact Or.inl fun t ht => (p t ht.le).trans (by rw [l t ht, ofReal_zero])
  · exact Or.inr ⟨E,e,fun t ht => (p t ht).trans (by rw [r t ht])⟩

lemma spatial {μ} (hμ : μ ∈ J) (t : ℝ) : (t • axis μ) 3 = 0 := by
  simp [axis,Ne.symm (Finset.mem_erase.mp hμ).1]

lemma space_conj (h : Char g) {μ} (hμ : μ ∈ J) (t : ℝ) :
    g ((-t) • axis μ) = conj (g (t • axis μ)) := by
  rw [← h.adj _ (spatial hμ t).ge,flip_smul,flip_space (Finset.mem_erase.mp hμ).1,neg_smul]

lemma space_norm (h : Char g) {μ} (hμ : μ ∈ J) (t : ℝ) :
    ‖g (t • axis μ)‖ = 1 := by
  have e := h.add ((-t) • axis μ) (t • axis μ) (spatial hμ _).ge (spatial hμ _).ge
  rw [space_conj h hμ, neg_smul,neg_add_cancel,h.zero] at e
  have m := congrArg norm e
  rw [norm_one,norm_mul,norm_conj] at m
  nlinarith [norm_nonneg (g (t • axis μ))]

lemma estimate (h : Char g) (t : ℝ) (ht : 0 < t) (u : ℝ) (hu : 0 < u)
    (he : g (t • axis 3) = (u:ℂ)) :
    u * ∑ μ ∈ J, ‖g (t • axis μ) - 1‖^2 ≤ (u-1)^2 := by
  have m : 0 ≤ (t • axis 3) 3 := by simpa using ht.le
  have l : 0 ≤ ((2*t) • axis 3) 3 := by simp [ht.le]
  have e : g ((2*t) • axis 3) = (u:ℂ) * u := by
    rw [mul_smul,two_smul,h.add _ _ m m,he]
  have p := h.pos t ht
  unfold step at p
  rw [re_sum,← Finset.sum_erase_add _ _ (Finset.mem_univ 3)] at p
  have a (μ) (hm : μ ∈ J) :
      (g ((2*t) • axis 3 + t • axis μ) + g ((2*t) • axis 3 + -t • axis μ) -
       (g ((2*t) • axis 3) + g ((2*t) • axis 3))).re =
       -(u*u) * ‖g (t • axis μ) - 1‖^2 := by
    rw [h.add _ _ l (spatial hm _).ge,h.add _ _ l (spatial hm _).ge,space_conj h hm,e,
      norm_sub_one_sq_eq_of_norm_eq_one (space_norm h hm t)]
    simp; ring
  rw [Finset.sum_congr (s₂ := J) rfl a,← Finset.mul_sum,
    h.add _ _ l m,show (2*t) • axis 3 + -t • axis 3 = t • axis 3 by module,e,he] at p
  simp only [add_re,sub_re,mul_re,mul_im,ofReal_re,ofReal_im] at p
  apply le_of_mul_le_mul_left _ hu
  linarith

lemma continuous_space (h : Char g) {E : ℝ}
    (e : ∀ t, 0 ≤ t → g (t • axis 3) = (Real.exp (-(t*E)) : ℂ))
    {μ} (hμ : μ ∈ J) : ContinuousAt (fun t : ℝ => g (t • axis μ)) 0 := by
  let u (t : ℝ) := Real.exp (-(|t| * E))
  have b (t : ℝ) : ‖g (t • axis μ) - 1‖ ≤ √((u t - 1)^2 / u t) := by
    by_cases z : t = 0
    · simp [z,h.zero,u]
    have p := abs_pos.mpr z
    have up : 0 < u t := Real.exp_pos _
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ up,mul_comm]
    have l : ‖g (t • axis μ) - 1‖ = ‖g (|t| • axis μ) - 1‖ := by
      rcases le_total 0 t with a|a
      · rw [abs_of_nonneg a]
      rw [abs_of_nonpos a,space_conj h hμ,← map_one (starRingEnd ℂ),← map_sub,norm_conj,map_one]
    rw [l]
    exact le_trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => ‖g (|t| • axis i) - 1‖^2)
        (fun i _ => sq_nonneg _) hμ) up.le) (estimate h _ p _ up (e _ p.le))
  have c : Continuous (fun t => √((u t - 1)^2 / u t)) := by unfold u; fun_prop (disch := intro x; exact (Real.exp_pos _).ne')
  have l : Tendsto (fun t => √((u t - 1)^2 / u t)) (𝓝 0) (𝓝 0) := by
    simpa [u] using (c.tendsto 0)
  rw [ContinuousAt,zero_smul,h.zero,tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l (fun t => norm_nonneg _) b


def quot (u : ℝ → ℂ) (t : ℝ) := t⁻¹ • (u t - 1)

lemma quotient (p : ℝ) :
    Tendsto (quot fun t : ℝ => cexp (t * (I*p))) (𝓝[>] 0) (𝓝 (I*p)) := by
  have d := (((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul_const (I*p)).cexp
  unfold quot; simpa using d.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)

lemma cone_bound (h : Char g) {E : ℝ}
    (e : ∀ t, 0 ≤ t → g (t • axis 3) = (Real.exp (-(t*E)) : ℂ))
    (p : Fin 4 → ℝ)
    (a : ∀ μ ∈ J, ∀ t : ℝ, g (t • axis μ) = cexp (t * (I*p μ))) :
    ∑ μ ∈ J, p μ ^ 2 ≤ E^2 := by
  let u (t : ℝ) := Real.exp (-(t*E))
  have d : HasDerivAt u (-E) 0 := by
    simpa [u] using (((hasDerivAt_id' (0:ℝ)).mul_const E).neg.exp)
  have l : Tendsto (fun t => (t⁻¹ * (u t - 1))^2) (𝓝[>] 0) (𝓝 (E^2)) := by
    simpa [u] using (d.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).pow 2
  have m : Tendsto u (𝓝[>] 0) (𝓝 1) := by
    simpa [u] using d.continuousAt.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  have s : Tendsto (fun t => ∑ μ ∈ J, ‖quot (fun v => g (v • axis μ)) t‖^2)
      (𝓝[>] 0) (𝓝 (∑ μ ∈ J,p μ ^ 2)) := by
    apply tendsto_finsetSum
    intro μ hm
    simp_rw [a μ hm]
    simpa using (quotient (p μ)).norm.pow 2
  rw [← one_mul (∑ μ ∈ J, p μ ^ 2)]
  refine le_of_tendsto_of_tendsto (m.mul s) l ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have b := estimate h t ht (u t) (Real.exp_pos _) (e _ (le_of_lt ht))
  simp only [quot,norm_smul,Real.norm_eq_abs,mul_pow, sq_abs,← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left b (sq_nonneg t⁻¹)]

lemma expand (a : Space) : ∑ μ, a μ • axis μ = a := by
  simpa [axis] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr a

lemma formula (h : Char g) {E : ℝ}
    (e : ∀ t, 0 ≤ t → g (t • axis 3) = (Real.exp (-(t*E)) : ℂ))
    (p : Space) (p3 : p 3 = E)
    (b : ∀ μ ∈ J, ∀ t : ℝ, g (t • axis μ) = cexp (t * (I*p μ)))
    (a : Space) (ha : 0 ≤ a 3) : g a = weight 3 (a 3) a p := by
  have l (s : Finset (Fin 4)) (hs : s ⊆ J) :
      (∑ μ ∈ s, a μ • axis μ) 3 = 0 ∧
      g (∑ μ ∈ s, a μ • axis μ) = cexp (I * (∑ μ ∈ s, a μ * p μ : ℝ)) := by
    induction s using Finset.induction_on with
    | empty => simp [h.zero]
    | @insert i s hi ih =>
      obtain ⟨hi', hs'⟩ := Finset.insert_subset_iff.mp hs
      obtain ⟨q,r⟩ := ih hs'
      rw [Finset.sum_insert hi,Finset.sum_insert hi,PiLp.add_apply,spatial hi',q,
        h.add _ _ (spatial hi' _).ge q.ge,b _ hi',r,← Complex.exp_add]
      refine ⟨zero_add _,congrArg _ ?_⟩
      push_cast; ring
  obtain ⟨q,r⟩ := l J (Finset.Subset.refl _)
  have eq := expand a
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 3)] at eq
  conv_lhs => rw [← eq]
  rw [h.add _ _ q.ge (by simpa using ha),r,e _ ha,Complex.ofReal_exp,← Complex.exp_add]
  simp [weight,p3,add_comm,J]

end
end TargetReconstruction.Rotation.Cone
