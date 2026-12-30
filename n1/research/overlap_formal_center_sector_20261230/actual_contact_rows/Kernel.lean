import Client

/-! Explicit kernel budget. In coordinates adapted to a kernel, only
ordinary surplus slots (and at first order one differentiated skew pair)
can cover the zero rows. No assumption that the complementary block is
nonsingular, or that the displayed zero rows exhaust the kernel. -/
set_option autoImplicit false
noncomputable section
open Actual1655 Finset
open scoped Matrix
namespace Contact1655
variable {I : Type} [Fintype I] [LinearOrder I]

def Covers (A : Mat I) (s : Finset I) (n : ℕ) :=
  ∃ z : Finset I, z ⊆ s ∧ n < z.card ∧ ∀ i ∈ z, ∀ j, A i j = 0

omit [Fintype I] in
theorem erase_cover {A : Mat I} {s : Finset I} {n : ℕ} (h : Covers A s (n+1))
    (i : I) : Covers A (s.erase i) n := by
  obtain ⟨z,sub,size,hz⟩ := h
  refine ⟨z.erase i,erase_subset_erase _ sub,?_,fun j hj => hz j (mem_of_mem_erase hj)⟩
  by_cases e : i ∈ z
  · rw [card_erase_of_mem e]
    omega
  · rw [erase_eq_of_notMem e]
    omega

theorem row_step (A : Mat I) (a : Aᵀ = -A) (s : Finset I) (i : I) (hi : i ∈ s) :
    exponential A s = rankSign i s *
      ∑ j ∈ s.erase i, A i j *
        (rankSign j (s.erase i) * exponential A ((s.erase i).erase j)) := by
  rw [← exp_spread A a s i hi,← mul_assoc,sign_square,one_mul]

theorem zero_wave (A : Mat I) (a : Aᵀ = -A) (s : Finset I) (h : Covers A s 0) :
    exponential A s = 0 := by
  obtain ⟨z,sub,size,hz⟩ := h
  obtain ⟨i,hi⟩ := card_pos.mp size
  rw [row_step A a s i (sub hi),sum_eq_zero fun j _ => by rw [hz i hi j,zero_mul],mul_zero]

variable {J : (ℂ → ℂ) → ℂ → Prop} (L : Calculus J)
include L

omit [LinearOrder I] [Fintype I] in
theorem jet_sum (s : Finset I) (f : I → ℂ → ℂ) (d : I → ℂ)
    (h : ∀ i ∈ s, J (f i) (d i)) :
    J (fun m => ∑ i ∈ s, f i m) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact L.const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact L.plus (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem wave_pair (A C : Mat I) (a : Aᵀ = -A) (c : Cᵀ = -C)
    (s : Finset I) : ∃ d, J (fun m => exponential (affine A C m) s) d ∧
      (Covers A s 2 → d = 0) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases emp : s = ∅
    · subst s
      simp only [exp_vac]
      exact ⟨0,L.const _,fun _ => rfl⟩
    have choice : ∃ i ∈ s, Covers A s 2 → ∀ j, A i j = 0 := by
      by_cases h : Covers A s 2
      · obtain ⟨z,sub,size,hz⟩ := h
        obtain ⟨i,hi⟩ := card_pos.mp (show 0 < z.card by omega)
        exact ⟨i,sub hi,fun _ => hz i hi⟩
      · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr emp
        exact ⟨i,hi,fun e => (h e).elim⟩
    obtain ⟨i,hi,hz⟩ := choice
    have sub (j : I) := Finset.ssubset_of_subset_of_ssubset
        (erase_subset j _) (erase_ssubset hi)
    let d (j : I) := Classical.choose (ih _ (sub j))
    let u (j : I) := (s.erase i).erase j
    let r (j : I) := rankSign j (s.erase i)
    let f (j : I) (m : ℂ) := affine A C m i j * (r j * exponential (affine A C m) (u j))
    let b (j : I) := (C i j - A i j) * (r j * exponential A (u j)) + A i j * (r j * d j)
    have hf (j : I) : J (f j) (b j) := by
      have h1 : J (fun m => affine A C m i j) (C i j - A i j) := by
        simp only [affine,Matrix.of_apply,mul_comm (C i j - A i j)]
        simpa only [zero_add] using L.plus (L.const (A i j)) (L.shift (L.const (C i j - A i j)))
      have h2 : J (fun m => exponential (affine A C m) (u j)) (d j) :=
        (Classical.choose_spec (ih _ (sub j))).1
      have h := L.times h1 (L.scale (r j) h2)
      rw [at0] at h
      exact h
    refine ⟨rankSign i s * ∑ j ∈ s.erase i, b j,?_,?_⟩
    · simp only [row_step _ (affine_skew A C a c _) s i hi]
      exact L.scale _ (jet_sum L _ f b fun j _ => hf j)
    · intro h
      have q (j : I) : exponential A (u j) = 0 :=
        zero_wave A a _ (erase_cover (erase_cover h i) j)
      rw [sum_eq_zero (fun j _ => by simp only [b,hz h j,q j,mul_zero,zero_mul,add_zero]),
        mul_zero]

theorem cover_rows (A C : Mat I) (a : Aᵀ = -A) (c : Cᵀ = -C)
    (rs : Rows I) (s : Finset I) (h : Covers A s (rs.length+2)) :
    J (fun m => cofactor false (exponential (affine A C m)) rs s) 0 := by
  induction rs generalizing s with
  | nil =>
    obtain ⟨d,p,q⟩ := wave_pair L A C a c s
    rw [q h] at p
    exact p
  | cons r rs ih =>
    let f (j : I) (m : ℂ) :=
      r j * (rankSign j s * cofactor false (exponential (affine A C m)) rs (s.erase j))
    have h' (j : I) : J (f j) 0 := by
      rw [List.length_cons,show rs.length + 1 + 2 = rs.length + 2 + 1 by omega] at h
      simpa only [mul_zero] using L.scale (r j) (L.scale (rankSign j s)
        (ih _ (erase_cover h j)))
    have q := jet_sum L s f (fun _ => 0) (fun j _ => h' j)
    rw [sum_const_zero] at q
    exact q

theorem kernel_derivative (e : Frame I) (A C : Mat I) (a : Aᵀ = -A) (c : Cᵀ = -C)
    (es os : Rows I) (h : ∀ r, r + es.length = os.length → Covers A univ (r+2)) :
    dSource e A C es os = 0 := by
  rw [dSource,differentiated16 L e A C a c]
  apply mul_eq_zero_of_right
  apply pair_vanish
  intro rs hr
  rw [List.length_reverse] at hr
  apply L.unique (jet_ordinary L e A C a c rs)
  simp only [ordinary,actRows_at]
  exact cover_rows L A C a c rs univ (h _ hr)


omit L in
theorem kernel_constant (A : Mat I) (a : Aᵀ = -A) (es os : Rows I)
    (h : ∀ r, r + es.length = os.length → Covers A univ r) :
    source A es os = 0 := by
  rw [identity16 A a]
  apply mul_eq_zero_of_right
  apply pair_vanish
  intro rs hr
  rw [List.length_reverse] at hr
  have f (t : Rows I) (s : Finset I) (z : Covers A s t.length) :
      cofactor false (exponential A) t s = 0 := by
    induction t generalizing s with
    | nil => exact zero_wave A a s z
    | cons r t ih =>
      rw [cofactor,sum_eq_zero fun j _ => by
        rw [ih _ (erase_cover z j),mul_zero,mul_zero]]
      rfl
  rw [ordinary,actRows_at]
  exact f _ _ (h _ hr)

end Contact1655
