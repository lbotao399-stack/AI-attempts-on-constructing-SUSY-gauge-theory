import TargetReconstruction.Rotation.ConeValues

/-! # Uniform bounds from the large-time bound for a single smeared word -/

namespace TargetReconstruction.Rotation.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {n : ℕ} {r : ℝ} {D : Dots V → ℂ}

lemma symm (h : RightAngles o G) (c : Fin n → ℂ) {w : Fin n → Dots V} (hw : ∀ i, Good 0 (w i))
    (a : Space) (ha : 0 ≤ a 3) :
    kernel o (dots G) c w (-flip a) = conj (kernel o (dots G) c w a) := by
  simp only [kernel,pair,flip_neg,flip_flip,map_sum,map_mul,conj_conj]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [adjoint h (hw j) ((hw i).push (a := flip a) (by simp [ha])),mul_comm (c j)]
  have e := entry (point_pos h) (hw i) (hw j) ha (b := 0) (z := 0) le_rfl
  simp only [flip_zero,push_zero,zero_sub,flip_neg,flip_flip,add_zero] at e
  rw [e]

private lemma average_bound (h : Laws o r D) (c : Fin n → ℂ) {v : Fin n → Dots V}
    (hv : ∀ i, Good r (v i)) :
    (pair o D c v 0).re ≤ ∑ i, ∑ j,
      ((conj (c i) * c i * D (mirrored o (v i) ++ v i)).re +
       (conj (c j) * c j * D (mirrored o (v j) ++ v j)).re) / 2 := by
  let A (i j) := (conj (c i) * c j * D (mirrored o (v i) ++ v j)).re
  have l (i j) : A i j + A j i ≤ A i i + A j j := by
    have p := h.pos 2 ![c i,-c j] ![v i,v j] (by intro k; fin_cases k <;> simp [hv])
    simp only [pair, Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,push_zero,
      map_neg,neg_mul,mul_neg,neg_neg,add_re,neg_re] at p
    unfold A
    linarith
  simp only [pair,push_zero,re_sum]
  change (∑ i, ∑ j, A i j) ≤ ∑ i, ∑ j, (A i i + A j j) / 2
  calc
    _ = ∑ i, ∑ j, (A i j + A j i) / 2 := by
      simp only [← Finset.sum_div,Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => A j i)]; ring
    _ ≤ _ := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by linarith [l i j]

private lemma time_upper (h : RightAngles o G) (c : Fin n → ℂ) {w : Fin n → Dots V}
    (hw : ∀ i, Good r (w i)) :
    ∃ C, ∀ t : ℝ, 0 ≤ t → (kernel o (eval G r) c w (t • axis 3)).re ≤ C := by
  have b (i) : ∃ C, ∀ t : ℝ, 0 ≤ t →
      ‖eval G r (mirrored o (w i) ++ pushed (-(t • axis 3)) (w i))‖ ≤ C := by
    have q := h.bounded _ _ (fun t => smear r (pushed (-(t • axis 3)) (w i)))
      (hw i).past (mirror o r _) (fun t _ => by
        simpa only [sub_eq_add_neg,Earlier,Moved] using move r (-(t • axis 3)) (w i))
    simpa only [eval,smear_append] using q
  choose C hC using b
  let B (i) := ‖conj (c i) * c i‖ * C i
  refine ⟨∑ i, ∑ j, (B i + B j)/2,fun t ht => ?_⟩
  let a := (t/2) • axis 3
  have ha : 0 ≤ a 3 := by simp [a]; positivity
  let v (i) := pushed (flip a) (w i)
  have hv (i) : Good r (v i) := (hw i).push (by simp [ha])
  have eq (i j) : eval G r (mirrored o (v i) ++ v j) =
      eval G r (mirrored o (w i) ++ pushed (-(t • axis 3)) (w j)) := by
    have q := entry (smear_pos h r) (hw i) (hw j) ha (b := a) (z := 0) ha
    rw [push_zero,flip_sub,flip_flip,add_zero,show flip a - a = -(t • axis 3) by
      simp only [a,flip_smul,flip_axis]; module] at q
    exact q
  have e : kernel o (eval G r) c w (t • axis 3) = pair o (eval G r) c v 0 := by
    simp only [kernel,pair,push_zero,eq,flip_smul,flip_axis,smul_neg]
  have q (i) : (conj (c i) * c i * eval G r (mirrored o (v i) ++ v i)).re ≤ B i := by
    apply (re_le_norm _).trans
    rw [norm_mul,eq]
    exact mul_le_mul_of_nonneg_left (hC i t ht) (norm_nonneg _)
  rw [e]
  refine (average_bound (smear_pos h r) c hv).trans ?_
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    div_le_div_of_nonneg_right (add_le_add (q i) (q j)) (by norm_num)

private lemma time_le (h : RightAngles o G) (c : Fin n → ℂ) {w : Fin n → Dots V}
    (hw : ∀ i, Good r (w i)) (t : ℝ) (ht : 0 ≤ t) :
    (kernel o (eval G r) c w (t • axis 3)).re ≤ (kernel o (eval G r) c w 0).re := by
  let f := kernel o (eval G r) c w
  let u (s : Set.Ici (0:ℝ)) := (f (s.val • axis 3)).re
  obtain ⟨C,b⟩ := time_upper h c hw
  have bd : BddAbove (Set.range u) := ⟨C, by rintro _ ⟨s,rfl⟩; exact b _ s.2⟩
  haveI : Nonempty (Set.Ici (0:ℝ)) := ⟨⟨t,ht⟩⟩
  let M := ⨆ s, u s
  have l : M ≤ ((f 0).re + M) / 2 := by
    apply ciSup_le
    rintro ⟨s,hs⟩
    have p := positive (smear_pos h r) c hw 2 ![1,-1] ![0,s • axis 3]
      (by intro i; fin_cases i <;> simp [show 0 ≤ s from hs])
    have e : 0 ≤ (f 0 - f (s • axis 3) + (-f (s • axis 3) + f ((s+s) • axis 3))).re := by
      simpa [Fin.sum_univ_two,sub_eq_add_neg,f,add_smul] using p
    have m : (f ((s+s) • axis 3)).re ≤ M := le_ciSup bd ⟨s+s, add_nonneg (show 0 ≤ s from hs) (show 0 ≤ s from hs)⟩
    change (f (s • axis 3)).re ≤ _
    simp only [add_re,sub_re,neg_re] at e
    linarith
  exact (le_ciSup bd ⟨t,ht⟩).trans (by change M ≤ (f 0).re; linarith)

lemma diagonal (h : RightAngles o G) (c : Fin n → ℂ) {w : Fin n → Dots V}
    (hw : ∀ i, Good 0 (w i)) :
    ∃ C, ∀ a : S, ‖kernel o (dots G) c w (a.val - flip a.val)‖ ≤ C := by
  let f := kernel o (dots G) c w
  refine ⟨(f 0).re,fun a => ?_⟩
  let t := 2*a.val 3
  have ht : 0 ≤ t := mul_nonneg (by norm_num) a.2
  have eq : a.val - flip a.val = t • axis 3 := by rw [flip,sub_sub_cancel]
  have ha : 0 ≤ (t • axis 3) 3 := by simpa using ht
  have p := positive (point_pos h) c hw 1 ![1] ![a.val] (by intro i; simpa using a.2)
  have p' : 0 ≤ (f (t • axis 3)).re := by simpa [f,eq] using p
  have z : conj (f (t • axis 3)) = f (t • axis 3) := by
    simpa [f] using (symm h c hw _ ha).symm
  change ‖f (a.val - flip a.val)‖ ≤ _
  rw [eq,← conj_eq_iff_re.mp z,norm_real,Real.norm_eq_abs,abs_of_nonneg p']
  have l (x : Space) (hx : 0 ≤ x 3) :
      Tendsto (fun r => (kernel o (eval G r) c w x).re) (𝓝[>] 0) (𝓝 (f x).re) :=
    (Complex.continuous_re.tendsto _).comp (pair_lim h c hw (flip x) (by simp [hx]))
  refine le_of_tendsto_of_tendsto (l _ ha) (l 0 le_rfl) ?_
  filter_upwards [eventually_all.mpr fun i => good_eventually ((good_iff _).mp (hw i))]
    with r hr using time_le h c hr t ht

end
end TargetReconstruction.Rotation.Cone
