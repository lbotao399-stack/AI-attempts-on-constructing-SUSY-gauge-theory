import YM.MassiveCompletion.PCACReadout

/-! # Error in the November six-flavor fit

This supplement is compiled only with the two pinned QCD sources.
The data may be complex and have different errors in opposite orientations.
In a difference of two fitted masses the shared pair cancels exactly. -/
set_option autoImplicit false
namespace QcdFit
open Finset YM.MassiveCompletion.SixFit YM.MassiveCompletion.SixFit.Squares
open YM.Massive.PCAC.Readout
noncomputable section
variable {b : PairMass} {m : Mass} {ε : ℝ}

/-- Subtract a genuine pair sum before estimating any row. -/
theorem subtract (b : PairMass) (m : Mass) (i : Fin 6) :
    average b i - m i = average (b - fitted m) i := by
  have row (j) : patch (b - fitted m) j = patch b j - (4*m j+∑ k, m k) := by
    rw [← folds]
    simp only [patch,Pi.sub_apply,fitted,sum_sub_distrib]
  have all : ∑ j, (4*m j+∑ k, m k) = 10*∑ k, m k := by
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  simp only [average,row,sum_sub_distrib,all]
  ring

/-- The row at i has five terms. The remainder has twenty directed terms. -/
lemma outside (h : ∀ i j, b i j = b j i) (i : Fin 6) :
    ∑ k, patch b k = 2 * patch b i +
      ∑ k ∈ univ.erase i, ∑ j ∈ (univ.erase k).erase i, b k j := by
  have inner (k) (hk : k ∈ univ.erase i) :
      ∑ j ∈ (univ.erase k).erase i, b k j = patch b k - b i k := by
    rw [sum_erase_eq_sub (mem_erase.mpr ⟨(ne_of_mem_erase hk).symm,mem_univ i⟩),h k i]
    rfl
  rw [sum_congr rfl inner,sum_sub_distrib]
  change _ = 2 * patch b i + ((∑ k ∈ univ.erase i, patch b k) - patch b i)
  rw [sum_erase_eq_sub (mem_univ i)]
  ring

lemma small_row (e : ∀ i j, i ≠ j → |b i j| ≤ ε) (i : Fin 6)
    (s : Finset (Fin 6)) (hs : s ⊆ univ.erase i) :
    |∑ j ∈ s, b i j| ≤ (s.card : ℝ)*ε := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun j hj => e i j (ne_of_mem_erase (hs hj)).symm)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

theorem singleton (h : ∀ i j, b i j = b j i)
    (e : ∀ i j, i ≠ j → |b i j| ≤ ε) (i : Fin 6) :
    |average b i| ≤ 3*ε/2 := by
  let z := ∑ k ∈ univ.erase i, ∑ j ∈ (univ.erase k).erase i, b k j
  have r : |patch b i| ≤ 5*ε := by
    simpa [patch] using small_row e i (univ.erase i) (by exact le_rfl)
  have d : |z| ≤ 20*ε := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ _ ∈ univ.erase i, 4*ε)
      (sum_le_sum fun k hk => ?_) ?_)
    · have hki : i ∈ univ.erase k := mem_erase.mpr ⟨(ne_of_mem_erase hk).symm,mem_univ i⟩
      simpa [card_erase_of_mem hki] using small_row e k ((univ.erase k).erase i) (erase_subset ..)
    simp
    linarith
  rw [average,outside h]
  change |(patch b i - (2*patch b i+z)/10)/4| ≤ _
  rw [abs_le] at r d ⊢
  constructor <;> linarith

theorem difference (h : ∀ i j, b i j = b j i)
    (e : ∀ i j, i ≠ j → |b i j| ≤ ε) (i j : Fin 6) (a : i ≠ j) :
    |average b i - average b j| ≤ 2*ε := by
  have bound (k l : Fin 6) (n : k ≠ l) : |patch b k - b k l| ≤ 4*ε := by
    have lk : l ∈ univ.erase k := mem_erase.mpr ⟨n.symm,mem_univ l⟩
    simpa [patch,card_erase_of_mem lk,sum_erase_eq_sub lk] using
      small_row e k ((univ.erase k).erase l) (erase_subset ..)
  have u := abs_le.mp (bound i j a)
  have v := abs_le.mp (bound j i a.symm)
  rw [h j i] at v
  rw [average,average,abs_le]
  constructor <;> linarith

theorem stability {Z : ComplexPairs}
    (e : ∀ i j, i ≠ j → ‖Z i j - ((m i + m j : ℝ) : ℂ)‖ ≤ ε) :
    (∀ i, |estimate Z i - m i| ≤ 3*ε/2) ∧
    ∀ i j, i ≠ j → |(estimate Z i - estimate Z j) - (m i - m j)| ≤ 2*ε := by
  let r := pairRead Z - fitted m
  have h (i j) : r i j = r j i := by
    simp only [r,Pi.sub_apply,fitted,pairRead_symm Z i j,add_comm (m i)]
  have z (i j) (a : i ≠ j) : |r i j| ≤ ε := by
    have x : |(Z i j).re-(m i+m j)| ≤ ε := by
      simpa using (Complex.abs_re_le_norm _).trans (e i j a)
    have y : |(Z j i).re-(m i+m j)| ≤ ε := by
      simpa [add_comm (m j)] using (Complex.abs_re_le_norm _).trans (e j i a.symm)
    simp only [r,Pi.sub_apply,pairRead,fitted]
    rw [abs_le] at x y ⊢
    constructor <;> linarith
  constructor
  · intro i
    rw [estimate,subtract]
    exact singleton h z i
  intro i j a
  rw [sub_sub_sub_comm,estimate,subtract,subtract]
  exact difference h z i j a


/-- The two density rescalings at the margin of Signals.Read. -/
theorem ratios {Z : ComplexPairs} {h : ℝ} (hp : 0 < h)
    (e : ∀ i j, i ≠ j → ‖Z i j - ((m i + m j : ℝ) : ℂ)‖ ≤ h / 100)
    (u : ∀ i, h ≤ m i) {i j : Fin 6} (n : i ≠ j) (v : h ≤ |m i - m j|)
    {b w : ℝ} (hb : |b - (m i + m j)| ≤ h/100) (hw : |w - (m i - m j)| ≤ h/100) :
    297*h/100 ≤ estimate Z i + estimate Z j ∧
    98*h/100 ≤ |estimate Z i - estimate Z j| ∧
    |b / (estimate Z i + estimate Z j) - 1| ≤ 4/297 ∧
    |w / (estimate Z i - estimate Z j) - 1| ≤ 3/98 := by
  obtain ⟨a,d⟩ := stability e
  have ai := abs_le.mp (a i)
  have aj := abs_le.mp (a j)
  have t := abs_le.mp (d i j n)
  have s : 3*h ≤ m i + m j := by
    rcases le_abs.mp v with hv|hv <;> linarith [u i,u j]
  have p : 297*h/100 ≤ estimate Z i + estimate Z j := by linarith
  have q : 98*h/100 ≤ |estimate Z i - estimate Z j| := by
    rcases le_abs.mp v with hv|hv
    · exact le_abs.mpr (Or.inl (by linarith))
    · exact le_abs.mpr (Or.inr (by linarith))
  refine ⟨p,q,?_,?_⟩
  · have hpos : 0 < estimate Z i + estimate Z j := by linarith
    rw [div_sub_one hpos.ne',abs_div,abs_of_pos hpos,div_le_iff₀ hpos,abs_le]
    rw [abs_le] at hb
    constructor <;> linarith
  · have hpos : 0 < |estimate Z i - estimate Z j| := by linarith
    rw [div_sub_one (abs_pos.mp hpos),abs_div,div_le_iff₀ hpos,abs_le]
    rw [abs_le] at hw
    constructor <;> linarith

/-- The least-squares functional in the public statement includes both
orientations and writes the zero on the diagonal explicitly. -/
theorem loss (b : PairMass) (u : Mass) :
    (∑ i, ∑ j, if i = j then 0 else (b i j - u i - u j)^2) = objective b u := by
  refine sum_congr rfl (fun i _ => ?_)
  rw [← sum_erase_add _ _ (mem_univ i), if_pos rfl, add_zero]
  refine sum_congr rfl (fun j hj => ?_)
  rw [if_neg (ne_of_mem_erase hj).symm, sub_sub]

/-- All numerical assertions in Signals.Masses follow from the two
pointwise error budgets, symmetry of the axial readings, and the margin.
No existence of a lattice trajectory is used or deduced here. -/
theorem calibration {h : ℝ} (hp : 0 < h) (u : ∀ i, h ≤ m i)
    (sep : ∀ i j, i ≠ j → h ≤ |m i - m j|) {v : PairMass}
    (s : ∀ i j, b i j = b j i)
    (he : ∀ i j, i ≠ j → |b i j - (m i + m j)| ≤ h/100)
    (hv : ∀ i j, i ≠ j → |v i j - (m i - m j)| ≤ h/100) :
    Fit b (average b) ∧
    (∀ x, x ≠ average b → objective b (average b) < objective b x) ∧
    (∀ i, 197*h/200 ≤ average b i) ∧
    Function.Injective (average b) ∧
    (∀ i j, i ≠ j → 0 < b i j) ∧
    (∀ i j, i ≠ j → 0 < v i j * (average b i - average b j)) := by
  have opt := fit b (fun i j _ => s i j)
  let Z : ComplexPairs := fun i j => (b i j : ℂ)
  have sym : pairRead Z = b := by
    ext i j
    simp only [pairRead,Z,Complex.ofReal_re,s j i]
    ring
  have data : ∀ i j, i ≠ j → ‖Z i j - ((m i + m j : ℝ) : ℂ)‖ ≤ h/100 := by
    intro i j hij
    unfold Z
    rw [← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs]
    exact he i j hij
  have eq : estimate Z = average b := by rw [estimate,sym]
  have result := stability data
  rw [eq] at result
  obtain ⟨a,d⟩ := result
  refine ⟨opt,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply lt_of_le_of_ne (opt x)
    intro tie
    exact hx (unique b x (fun i j _ => s i j) (fun y => tie ▸ opt y))
  · intro i
    linarith [(abs_le.mp (a i)).1,u i]
  · intro i j hij
    by_contra ne
    have bound := d i j ne
    rw [hij,sub_self,zero_sub,abs_neg] at bound
    linarith [sep i j ne]
  · intro i j ne
    linarith [u i,u j,(abs_le.mp (he i j ne)).1]
  · intro i j ne
    have e := abs_le.mp (hv i j ne)
    have f := abs_le.mp (d i j ne)
    rcases le_abs.mp (sep i j ne) with w|w
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- At one flavor every trial value gives the same empty loss. -/
theorem one_flavor (b : Fin 1 → Fin 1 → ℝ) (m : Fin 1 → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, (b i j - (m i + m j))^2 = 0 := by
  simp

end
end QcdFit
