import ExactContacts.ChoiceAction
import ExactContacts.Covariance

/-!
# The same retraction at every lattice and label

Each nonzero matrix element preserves the exact weight, so the original
coefficient bound loses no power of the spacing. The bound uses the
finite set of words in the original filtration, independent of volume.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap LatticeCharacter
open SectorGap.LocalOrder SectorGap.LocalOrder.Jets
namespace ExactContacts

theorem choose_entry {l u : List Factor} (e : wordWeight l ≠ wordWeight u) :
    coeffL l (chooseRows (word u)) = 0 := by
  rw [choose_word]
  split
  · exact (coeff_word l u).trans (if_neg fun d : u = l => e (by rw [d]))
  exact slice_coeff (best_word u).inside e

theorem low_coeff {l : List Factor} (e : wordWeight l ≤ 13) (P : Raw) :
    coeff l (chooseRows P) = coeff l P := by
  change coeffL l (chooseRows P) = coeffL l P
  induction P using by_words with
  | word u =>
    change coeffL l (chooseRows (word u)) = coeffL l (word u)
    by_cases t : wordWeight l = wordWeight u
    · rw [choose_word,if_pos (retained_short (t ▸ e))]
    rw [choose_entry t]
    exact ((coeff_word l u).trans (if_neg fun d : u = l => t (by rw [d]))).symm
  | add P Q h k => rw [map_add,map_add,h,k,map_add]
  | smul c P h => rw [map_smul,map_smul,h,map_smul]

variable {tr : Trajectory} (R : Renormalization tr)

theorem choose_bound (n : ℕ) (V : Label) (hv : V ∈ Label.dim n)
    (γ : List (Fin 4)) (l : List Factor) (ε : ℝ) (he : 0 < ε) :
    ∃ D : ℝ, ∀ i N, ‖coeffL l (chooseRows (R.ren i N V γ))‖ ≤
      D * tr.a N ^ Quartic.exponent ε n γ l := by
  choose C h using fun u => R.ren_bound n V hv γ u ε he
  refine ⟨∑ u ∈ Wick.roster (n - 2*γ.length), C u * ‖coeffL l (chooseRows (word u))‖,
    fun i N => ?_⟩
  have e := Wick.expand_raw (P := R.ren i N V γ) (k := n - 2*γ.length) (R.ren_dim i N n V hv γ).1
  rw [e,map_sum,map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [map_smul,map_smul,smul_eq_mul,norm_mul]
  by_cases d : wordWeight l = wordWeight u
  · refine (mul_le_mul_of_nonneg_right (h u i N) (norm_nonneg _)).trans ?_
    unfold Quartic.exponent
    rw [d,mul_right_comm]
  simp only [choose_entry d,norm_zero,mul_zero,zero_mul,le_refl]

def chosen : Renormalization tr where
  ren i N := (Finsupp.mapRange.linearMap chooseRows).comp (R.ren i N)
  ren_dim i N n V h γ := choose_polynomial (R.ren_dim i N n V h γ)
  ren_bound n V h γ l ε he := choose_bound R n V h γ l ε he

theorem chosen_row (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    (chosen R).ren i N V γ = chooseRows (R.ren i N V γ) := rfl

theorem same_class (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    classicalZero.mkQ ((chosen R).ren i N V γ) = classicalZero.mkQ (R.ren i N V γ) :=
  choose_class _

theorem chosen_fixed :
    chosen R = R ↔ ∀ i N V γ, R.ren i N V γ ∈ retainedSpace := by
  constructor
  · intro e i N V γ
    exact (choose_iff _).mp ((chosen_row R i N V γ).symm.trans (by rw [e]))
  exact fun h => eq_ren fun i N V γ => choose_fixed (h i N V γ)

theorem chosen_twice : chosen (chosen R) = chosen R :=
  (chosen_fixed _).mpr fun i N V γ => choose_inside (R.ren i N V γ)

theorem chosen_low {V : Label} (h : V ∈ Label.dim 13) (i N : ℕ) :
    (chosen R).ren i N V = R.ren i N V :=
  Finsupp.ext fun γ => choose_fixed (short_le (Nat.sub_le _ _) (R.ren_dim i N 13 V h γ).1)

theorem chosen_turn
    (h : ∀ i N V γ, rawQuarter (R.ren i N V γ) = R.ren i N (lQuarter V) γ)
    (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    rawQuarter ((chosen R).ren i N V γ) = (chosen R).ren i N (lQuarter V) γ := by
  rw [chosen_row,← choose_chiral,h,chosen_row]

theorem choose_parity (P : Raw) : chooseRows (par P) = par (chooseRows P) := by
  simp only [parity_reflections,choose_mirror]

theorem chosen_covariant (c : Covariant R) : Covariant (chosen R) := by
  constructor
  · intro μ V
    funext i N
    apply Finsupp.ext
    intro γ
    change (chosen R).ren i N (lrefl μ V) γ = sign μ γ • refl μ ((chosen R).ren i N V γ)
    rw [chosen_row,coefficient_refl c,map_smul,choose_mirror,chosen_row]
  · intro V
    funext i N
    apply Finsupp.ext
    intro γ
    change (chosen R).ren i N (lpar V) γ = par ((chosen R).ren i N V γ)
    rw [chosen_row,coefficient_par c,choose_parity,chosen_row]

end ExactContacts
