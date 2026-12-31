import TargetReconstruction.Periodic.WordNCells
import TargetReconstruction.Periodic.WordNReflect

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace WordN


open scoped Classical

variable {α : Type}

def labels (A : Finset α) : Finset (Label α) := A ×ˢ Finset.univ

theorem labels_mem (v : Label α) (A : Finset α) : v ∈ labels A ↔ v.1 ∈ A := by
  simp [labels]

theorem stable (A : Finset α) (μ : Fin 4) (v : Label α) (hv : v ∈ labels A) :
    theta μ v ∈ labels A := by
  rw [labels_mem] at hv ⊢
  exact hv

structure Rates (α : Type) where
  C : Finset α → ℝ
  K : Finset α → ℕ
  r : Finset α → ℕ

def Rates.B (R : Rates α) (ℓ : ℝ) (A : Finset α) (ε : ℝ) :=
  Real.exp (|R.C A| * ℓ ^ 4) * max 1 (|R.C A| / ε ^ R.K A)

theorem Rates.pos (R : Rates α) (ℓ : ℝ) (A : Finset α) (ε : ℝ) : 0 ≤ R.B ℓ A ε :=
  mul_nonneg (Real.exp_pos _).le (le_max_of_le_left zero_le_one)

def Rates.constants (R : Rates α) (ℓ : ℝ) : Constants α where
  M A := 2 * (Real.exp (|R.C A| * ℓ ^ 4) * max 1 |R.C A|)
  K := R.K
  r := R.r
  one_le A := by
    have h : 1 ≤ Real.exp (|R.C A| * ℓ ^ 4) := Real.one_le_exp_iff.mpr (by positivity)
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_mul_of_one_le_of_one_le h (le_max_left _ _))

theorem Rates.le (R : Rates α) (ℓ : ℝ) (A : Finset α) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    2 * R.B ℓ A ε ≤ (R.constants ℓ).M A / ε ^ R.K A := by
  have hp : 0 < ε ^ R.K A := by positivity
  have hm : max 1 (|R.C A| / ε ^ R.K A) ≤ max 1 |R.C A| / ε ^ R.K A := by
    apply max_le
    · rw [le_div_iff₀ hp, one_mul]
      exact (pow_le_one₀ he.le he').trans (le_max_left _ _)
    · exact div_le_div_of_nonneg_right (le_max_right _ _) hp.le
  simp only [Rates.B,Rates.constants]
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le) (by norm_num)

theorem prod_le {a b : α → ℝ} (l : List α) (ha : ∀ e ∈ l, 0 ≤ a e)
    (hab : ∀ e ∈ l, a e ≤ b e) : (l.map a).prod ≤ (l.map b).prod := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    simp only [List.forall_mem_cons] at ha hab
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    exact mul_le_mul hab.1 (ih ha.2 hab.2)
      (List.prod_nonneg (by simpa only [List.forall_mem_map] using ha.2)) (ha.1.trans hab.1)

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {d : ℕ → ℝ} {S : ℕ → Word V → ℂ} {i : ℕ}

def Good (o : Ops V) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ) (R : Rates V)
    (i : ℕ) (A : Finset V) :=
  Many (d i) (corr o (S i)) (labels A) (R.C A) (R.K A) (R.r A)

theorem rates (h : PeriodicLaws o d S) :
    ∃ R : Rates V, ∀ A, ∀ᶠ i in atTop, Good o d S R i A := by
  choose C K r hh using fun A => h.many ((labels A).image (rho o))
  refine ⟨⟨C,K,r⟩, fun A => ?_⟩
  filter_upwards [hh A] with i hi ε w he he' hl hw
  have hm := nice_read (o := o) hw
  have ht := hi ε _ he he' (by
    simp only [List.forall_mem_map]
    exact fun e h => Finset.mem_image_of_mem (rho o) (hl e h))
    (apart he hm) (fun e h x hx j => (hm.inside e h x hx j).trans (by linarith))
  rw [List.map_map] at ht
  exact ht

variable {ℓ : ℝ} {R : Rates V} {H : ℕ}

theorem apply_cell (cell : CellNode) (h : PeriodicLaws o d S)
    (hl : 0 < ℓ) (hH : 1 ≤ H) (he : d i = 2 * H * ℓ)
    (N : Finset Index) (A : Index → Finset V) (E : Index → ℝ)
    (hs : ∀ n, A n ⊆ N.biUnion A) (hp : ∀ n, 0 < E n ∧ E n ≤ 1)
    (hg : Good o d S R i (N.biUnion A)) (ha : ∀ n, Good o d S R i (A n))
    (c : Label V × Test → Index) (a : Word (Label V))
    (hw : InCells ℓ (fun n => ⟨labels (A n),E n⟩) c a)
    (hr : ∀ e ∈ a, Range H (c e)) (hu : ∀ e ∈ a, size (R.r (A (c e))) e.2 ≤ 1) :
    corr o (S i) a ≤ (a.map fun e => R.B ℓ (A (c e)) (E (c e))).prod := by
  exact cell _ _ _ _ _ _ (labels (N.biUnion A)) (box h i) invol hl hH he
    (stable _) ⟨_,_,_,hg⟩ (fun n => ⟨labels (A n),E n⟩) (R.C ∘ A) (R.K ∘ A) (R.r ∘ A)
    (fun n v hv => (labels_mem _ _).mpr (hs n ((labels_mem _ _).mp hv))) (fun _ => stable _) hp ha
    c a hw hr hu

end WordN
end
end TargetReconstruction.Periodic
