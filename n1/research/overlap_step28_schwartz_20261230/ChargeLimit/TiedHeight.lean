import ChargeLimit.WeakDamping

/-! Omit just one time gap. The other gaps remain strict at the
first boundary, so only the adjacent pair needs to be turned into
the tube by the Euclidean rotation. -/
noncomputable section
open Paper Complex Filter
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered Tubes
variable {k : ℕ} {i j a b : Fin k} {t ε : ℝ}

def date (j a : Fin k) : ℕ := k - a.val + if j.val ≤ a.val then 1 else 0

lemma date_eq (hij : i.val + 1 = j.val) : date j i = date j j := by
  unfold date
  split_ifs <;> omega

lemma date_le (j : Fin k) (hab : a < b) : date j b ≤ date j a := by
  unfold date
  split_ifs <;> omega

lemma date_lt (hij : i.val + 1 = j.val) (hab : a < b) (hne : ¬(a=i ∧ b=j)) :
    date j b < date j a := by
  unfold date
  split_ifs <;> omega

lemma date_swap (hij : i.val + 1 = j.val) (a : Fin k) :
    date j (Equiv.swap i j a) = date j a := by
  by_cases h : a = i
  · simp [h,date_eq hij]
  by_cases h' : a = j
  · simp [h',date_eq hij]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

def layer (j : Fin k) : ComplexPoints k := fun a μ =>
  if μ = 3 then -(date j a:ℂ) * I else 0

def tied (j : Fin k) (t ε : ℝ) (x : Points k) : ComplexPoints k :=
  (t:ℂ) • layer j + shifted ε x

lemma tied_continuous (j : Fin k) (t : ℝ) :
    Continuous (fun p : ℝ × Points k => tied j t p.1 p.2) := by
  apply continuous_const.add
  exact continuous_pi fun a => continuous_pi fun μ => by
    by_cases h : μ = 3 <;> simp [shifted,h] <;> fun_prop

lemma tied_time (j : Fin k) (t ε : ℝ) (x : Points k) (a : Fin k) :
    (tied j t ε x a 3).im = -(t * date j a + ε * (k - (a.val:ℝ))) := by
  simp [tied,layer,shifted,mul_im,mul_re]
  ring

lemma tied_space (j : Fin k) (t ε : ℝ) (x : Points k) (a : Fin k)
    {μ : Fin 4} (hμ : μ ≠ 3) : tied j t ε x a μ = (x a μ:ℂ) := by
  simp [tied,layer,shifted,hμ]

lemma tied_swap (hij : i.val + 1 = j.val) (t : ℝ) (x : Points k) :
    tied j t 0 x ∘ Equiv.swap i j = tied j t 0 (x ∘ Equiv.swap i j) := by
  funext a μ
  simp [tied,layer,shifted,date_swap hij]

def inside (a b : Fin k) : Set (ComplexPoints k) :=
  {z | (z a 3 - z b 3).im < 0 ∧
    0 < lorentzForm (fun μ => (z a μ - z b μ).im) (fun μ => (z a μ - z b μ).im)}

lemma tied_inside (j : Fin k) (t ε : ℝ) (x : Points k)
    (h : t * date j b + ε * (k - (b.val:ℝ)) < t * date j a + ε * (k - (a.val:ℝ))) :
    tied j t ε x ∈ inside a b := by
  have ht : (tied j t ε x a 3 - tied j t ε x b 3).im < 0 := by
    rw [sub_im,tied_time,tied_time]
    linarith
  refine ⟨ht,?_⟩
  have hz := mul_pos_of_neg_of_neg ht ht
  simpa [lorentzForm,metric,Fin.sum_univ_four,tied_space] using hz

theorem tied_tube (j : Fin k) (ht : 0 ≤ t) (he : 0 < ε) (x : Points k) :
    tied j t ε x ∈ tube k := by
  intro a b hab
  refine tied_inside j t ε x (add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by exact_mod_cast date_le j hab) ht) ?_)
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (by exact_mod_cast hab) _) he

theorem layer_weak (j : Fin k) : Weak (layer j) := by
  intro ξ hξ
  rw [zero_mul]
  have hc : Continuous (fun ε : ℝ => tied j 1 ε 0) :=
    (tied_continuous j 1).comp (continuous_id.prodMk continuous_const)
  have he : tied j 1 0 0 = layer j := by
    funext a μ
    simp [tied,shifted]
  have hh : Continuous (fun ε : ℝ => inner ℝ (imaginary (tied j 1 ε 0)) ξ) :=
    ((imaginary_continuous k).comp hc).inner continuous_const
  rw [← he]
  refine ge_of_tendsto (hh.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨δ,hδ,hm⟩ := cone_margin (tied_tube j zero_le_one hε 0)
  exact (mul_nonneg hδ.le (norm_nonneg _)).trans (hm ξ hξ)

end ChargeLimit.Rotation
