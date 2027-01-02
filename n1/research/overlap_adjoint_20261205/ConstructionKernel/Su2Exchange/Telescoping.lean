import Su2Quartic.HybridExtension

/-! Connected components of the opened labeled supports, defined by finite cuts. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


/-- A cut has no open constraint meeting both sides. -/
def Closed (X : E → Finset I) (L : Finset E) (S : Finset I) : Prop :=
  ∀ e ∈ L, ∀ i ∈ X e, ∀ j ∈ X e, i ∈ S → j ∈ S

variable {X : E → Finset I} {L : Finset E} {S T : Finset I} {i j k : I}

def joined (X : E → Finset I) (L : Finset E) (i j : I) : Prop :=
  ∀ S, Closed X L S → i ∈ S → j ∈ S

open Classical in
def cluster (X : E → Finset I) (L : Finset E) (i : I) : Finset I :=
  univ.filter (joined X L i)

omit [DecidableEq I] in
theorem mem_cluster : j ∈ cluster X L i ↔ joined X L i j := by
  classical
  simp [cluster]

omit [Fintype I] [DecidableEq I] in
theorem join_self : joined X L i i := fun _ _ hi => hi

omit [Fintype I] [DecidableEq I] in
theorem join_next (h : joined X L i j) (h' : joined X L j k) : joined X L i k :=
  fun S hs hi => h' S hs (h S hs hi)

omit [Fintype I] in
theorem cut_diff (hs : Closed X L S) (ht : Closed X L T) : Closed X L (S \ T) := by
  intro e he i hi j hj h
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  exact mem_sdiff.mpr ⟨hs e he i hi j hj a,fun c => b (ht e he j hj i hi c)⟩

omit [DecidableEq I] in
theorem cut_all : Closed X L univ := fun _ _ _ _ j _ _ => mem_univ j

theorem join_symm (h : joined X L i j) : joined X L j i := by
  intro S hs hj
  by_contra hn
  have h' := h _ (cut_diff cut_all hs) (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
  exact (mem_sdiff.mp h').2 hj

omit [DecidableEq I] in
theorem cut_cluster : Closed X L (cluster X L i) := by
  intro e he j hj k hk h
  exact mem_cluster.mpr (join_next (mem_cluster.mp h)
    (fun _ hs => hs e he j hj k hk))

omit [DecidableEq I] in
theorem cluster_subset (h : Closed X L S) (hi : i ∈ S) : cluster X L i ⊆ S :=
  fun _ hj => mem_cluster.mp hj S h hi

theorem cluster_eq (h : j ∈ cluster X L i) : cluster X L j = cluster X L i := by
  have h' := mem_cluster.mp h
  ext k
  simp only [mem_cluster]
  exact ⟨join_next h',join_next (join_symm h')⟩

omit [DecidableEq I] in
theorem cluster_edge {e : E} (he : e ∈ L) (hi : i ∈ X e) (hj : j ∈ X e) :
    j ∈ cluster X L i :=
  mem_cluster.mpr (fun _ hs => hs e he i hi j hj)

end XuGap.Su2Construction.Exchange
end

/-! Unordered replica choices and oscillation on the full hybrid cube. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


/-- At each site the bit selects the first or the second field. -/
abbrev Mask (I : Type) := I → Bool

def toggle (S : Finset I) (a : Mask I) : Mask I :=
  fun i => if i ∈ S then !(a i) else a i

omit [Fintype I] in
theorem toggle_twice (S : Finset I) (a : Mask I) : toggle S (toggle S a) = a := by
  funext i
  by_cases h : i ∈ S <;> simp [toggle,h]

omit [Fintype I] in
theorem toggle_comm (S T : Finset I) (a : Mask I) :
    toggle S (toggle T a) = toggle T (toggle S a) := by
  funext i
  by_cases h : i ∈ S <;> by_cases h' : i ∈ T <;> simp [toggle,h,h']

omit [Fintype I] in
theorem toggle_rest {S T : Finset I} (h : T ⊆ S) (a : Mask I) :
    toggle (S \ T) (toggle T a) = toggle S a := by
  funext i
  by_cases hi : i ∈ T
  · simp [toggle,hi,h hi]
  simp [toggle,hi]

omit [Fintype I] in
theorem toggle_none (a : Mask I) : toggle ∅ a = a := by
  funext i
  simp [toggle]

def switchPerm (S : Finset I) : Equiv.Perm (Mask I) :=
  ⟨toggle S,toggle S,toggle_twice S,toggle_twice S⟩

theorem switch_sum {A : Type} [AddCommMonoid A] (S : Finset I) (f : Mask I → A) :
    ∑ a, f (toggle S a) = ∑ a, f a :=
  Equiv.sum_comp (switchPerm S) f

def Oscillation (f : Mask I → ℂ) (d : I → ℝ) : Prop :=
  ∀ S a, ‖f a - f (toggle S a)‖ ≤ ∑ i ∈ S, d i

variable {f g : Mask I → ℂ} {d b : I → ℝ}

omit [Fintype I] in
theorem move_observable (h : Oscillation f d) (T : Finset I) :
    Oscillation (fun a => f (toggle T a)) d := by
  intro S a
  dsimp only
  rw [toggle_comm T]
  exact h S _

omit [Fintype I] in
theorem site_oscillation (h : ∀ i a, ‖f a - f (toggle {i} a)‖ ≤ d i) : Oscillation f d := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp [toggle_none]
  | @insert i T hi ih =>
    intro a
    have hx : insert i T \ ({i} : Finset I) = T := by
      ext k
      by_cases hk : k = i <;> simp [hk,hi]
    rw [← toggle_rest (singleton_subset_iff.mpr (mem_insert_self i T)) a,hx,sum_insert hi]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (h i a) (ih (toggle {i} a)))

/-- The unnormalized doubled observable. All products are bilinear. -/
def paired (w : Mask I → ℝ) (f g : Mask I → ℂ) (S : Finset I) :=
  ∑ a, (w a:ℂ) * (f a - f (toggle S a)) * (g a - g (toggle univ a))

end XuGap.Su2Construction.Exchange
end

/-! Exact cancellation of the signed bilinear product upon exchanging one open component. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {w : Mask I → ℝ} {S T : Finset I}
    {f g : Mask I → ℂ} {d b : I → ℝ}

theorem double_pair (hw : ∀ a, w (toggle T a) = w a) (f g : Mask I → ℂ) :
    2 * paired w f g T =
    ∑ a, (w a:ℂ) * (f a - f (toggle T a)) *
      ((g a - g (toggle T a)) - (g (toggle univ a) - g (toggle T (toggle univ a)))) := by
  let H := fun a => (w a:ℂ) * (f a - f (toggle T a)) * (g a - g (toggle univ a))
  change 2 * (∑ a, H a) = _
  rw [two_mul]
  conv_lhs => rhs; rw [← switch_sum T H]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  dsimp [H]
  rw [hw,toggle_twice,toggle_comm univ T]
  ring

theorem one_cut (hw : ∀ a, w (toggle T a) = w a) (hp : ∀ a, 0 ≤ w a)
    (hf : Oscillation f d) (hg : Oscillation g b) :
    ‖paired w f g T‖ ≤ (∑ a, w a) * ((∑ i ∈ T, d i) * ∑ j ∈ T, b j) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [← show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,← norm_mul,double_pair hw]
  rw [Complex.norm_ofNat,Finset.sum_mul,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro a _
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp a)]
  have hd := (norm_nonneg _).trans (hf T a)
  have hh := (norm_sub_le _ _).trans (add_le_add (hg T a) (hg T (toggle univ a)))
  calc
    _ ≤ w a * (∑ i ∈ T, d i) * ((∑ j ∈ T, b j) + ∑ j ∈ T, b j) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hf T a) (hp a)) hh
        (norm_nonneg _) (mul_nonneg (hp a) hd)
    _ = _ := by ring

theorem split_pair (w : Mask I → ℝ) (f g : Mask I → ℂ) (h : T ⊆ S) :
    paired w f g S = paired w (fun a => f (toggle T a)) g (S \ T) + paired w f g T := by
  unfold paired
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  dsimp only
  rw [toggle_comm T,toggle_rest h]
  ring

end XuGap.Su2Construction.Exchange
end

/-! Telescope over disjoint components of the finite open hypergraph. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {w : Mask I → ℝ} {S T : Finset I}
    {f g : Mask I → ℂ} {d b : I → ℝ}

variable {X : E → Finset I} {L : Finset E}

theorem within_cluster (X : E → Finset I) (L : Finset E) (i : I) (d b : I → ℝ) :
    (∑ j ∈ cluster X L i, d j) * (∑ k ∈ cluster X L i, b k) =
    ∑ j ∈ cluster X L i, d j * ∑ k ∈ cluster X L j, b k := by
  rw [sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [cluster_eq hj]

theorem cut_estimate (hw : ∀ U, Closed X L U → ∀ a, w (toggle U a) = w a)
    (hp : ∀ a, 0 ≤ w a) (hf : Oscillation f d) (hg : Oscillation g b)
    (hs : Closed X L S) :
    ‖paired w f g S‖ ≤ (∑ a, w a) * ∑ i ∈ S, d i * ∑ j ∈ cluster X L i, b j := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl|⟨i,hi⟩
    · simp [paired,toggle_none]
    have h := cluster_subset hs hi
    have hn : (cluster X L i).Nonempty := ⟨i,mem_cluster.mpr join_self⟩
    have h1 := ih _ (sdiff_ssubset h hn) (move_observable hf (cluster X L i))
      (cut_diff hs cut_cluster)
    have h2 := one_cut (hw (cluster X L i) cut_cluster) hp hf hg
    rw [within_cluster] at h2
    rw [split_pair w f g h]
    apply (norm_add_le _ _).trans
    apply (add_le_add h1 h2).trans
    rw [← mul_add,sum_sdiff h]

/-- Sum over all orientations before integration. This applies to complex
bilinear observables without imposing a conjugation or a sign. -/
theorem swap_bound (hw : ∀ U, Closed X L U → ∀ a, w (toggle U a) = w a)
    (hp : ∀ a, 0 ≤ w a) (hf : Oscillation f d) (hg : Oscillation g b) :
    ‖paired w f g univ‖ ≤
      ∑ i, ∑ j, (if j ∈ cluster X L i then ∑ a, w a else 0) * (d i * b j) := by
  apply (cut_estimate hw hp hf hg cut_all).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum,mul_sum]
  simp only [ite_mul,zero_mul,← Finset.sum_filter,filter_mem_eq_inter,univ_inter,le_refl]

end XuGap.Su2Construction.Exchange
end
