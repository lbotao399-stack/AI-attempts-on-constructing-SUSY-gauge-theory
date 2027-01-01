import TargetReconstruction.Periodic.WordNRates
import TargetReconstruction.Periodic.WordNExpand

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace WordN

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {d : ℕ → ℝ} {S : ℕ → Word V → ℂ} {i : ℕ}

variable {ℓ : ℝ} {κ : Index → Kind V} {c : V × Test → Index}
    {R : Rates V} {H : ℕ} {w : Word V}

/-- Empty cells use the empty set of labels and margin one. -/
def localKind (κ : Index → Kind V) (N : Finset Index) (n : Index) : Kind V :=
  if n ∈ N then κ n else ⟨∅,1⟩

theorem unit_bound (cell : CellNode) (h : PeriodicLaws o d S)
    (hl : 0 < ℓ) (hH : 1 ≤ H) (he : d i = 2 * H * ℓ)
    (hw : InCells ℓ κ c w) (hr : ∀ e ∈ w, Range H (c e))
    (N : Finset Index)
    (A : Index → Finset V) (E : Index → ℝ)
    (ha : ∀ e ∈ w, A (c e) = (κ (c e)).labels)
    (hb : ∀ e ∈ w, E (c e) = (κ (c e)).ε)
    (hs : ∀ n, A n ⊆ N.biUnion A) (hp : ∀ n, 0 < E n ∧ E n ≤ 1)
    (hg : Good o d S R i (N.biUnion A)) (hm : ∀ n, Good o d S R i (A n))
    (a : Word (Label V)) (hf : List.Forall₂ (Fits (fun e => R.r (A (c e)))) w a) :
    corr o (S i) a ≤ (w.map fun e => R.B ℓ (A (c e)) (E (c e))).prod := by
  obtain ⟨l,rfl,rfl,ht⟩ := pairs hf
  let c' : Label V × Test → Index := fun e => locate ℓ e.2
  have eq (e) (he : e ∈ l) : c' e.2 = c e.1 :=
    locate_eq hl (hw.pos _ (List.mem_map_of_mem he)).1
      ((ht e he).2.1.trans (hw.supp _ (List.mem_map_of_mem he))) (ht e he).2.2.1
  have hi : InCells ℓ (fun n => ⟨labels (A n),E n⟩) c' (l.map Prod.snd) := by
    constructor
    · simp only [List.forall_mem_map]
      intro e he
      rw [eq e he,labels_mem,(ht e he).1,ha _ (List.mem_map_of_mem he)]
      exact hw.label _ (List.mem_map_of_mem he)
    · exact fun e _ => hp (c' e)
    · simp only [List.forall_mem_map]
      intro e he
      rw [eq e he,hb _ (List.mem_map_of_mem he)]
      exact (ht e he).2.1.trans (hw.supp _ (List.mem_map_of_mem he))
    · rw [List.pairwise_map]
      have sep := List.pairwise_map.mp hw.sep
      refine sep.imp_of_mem fun {e f} he hf hs => ?_
      rw [eq e he,eq f hf,hb _ (List.mem_map_of_mem he)]
      exact fun h x hx y hy => hs h x ((ht e he).2.1 hx) y ((ht f hf).2.1 hy)
  have h1 : ∀ e ∈ l.map Prod.snd, Range H (c' e) := by
    simp only [List.forall_mem_map]
    intro e he
    rw [eq e he]
    exact hr _ (List.mem_map_of_mem he)
  have h2 : ∀ e ∈ l.map Prod.snd, size (R.r (A (c' e))) e.2 ≤ 1 := by
    simp only [List.forall_mem_map]
    intro e he
    rw [eq e he]
    exact (ht e he).2.2.2
  refine (apply_cell cell h hl hH he N A E hs hp hg hm c' _ hi h1 h2).trans_eq ?_
  rw [List.map_map,List.map_map]
  congr 1
  exact List.map_congr_left fun e he => by simp only [Function.comp_apply,eq e he]

theorem bound (cell : CellNode) (h : PeriodicLaws o d S) (hl : 0 < ℓ)
    (he : ∀ᶠ i in atTop, ∃ H : ℕ, d i = 2 * H * ℓ)
    (good : ∀ A, ∀ᶠ i in atTop, Good o d S R i A)
    (hw : InCells ℓ κ c w) :
    ∀ᶠ i in atTop, ‖S i w‖ ≤ (R.constants ℓ).factors κ c w := by
  classical
  let N := (w.map c).toFinset
  let A := fun n => (localKind κ N n).labels
  let E := fun n => (localKind κ N n).ε
  have hn : ∀ e ∈ w, c e ∈ N := fun _ he => List.mem_toFinset.mpr (List.mem_map_of_mem he)
  have ha : ∀ e ∈ w, A (c e) = (κ (c e)).labels := fun e he => by simp [A,localKind,hn e he]
  have hb : ∀ e ∈ w, E (c e) = (κ (c e)).ε := fun e he => by simp [E,localKind,hn e he]
  have hp (n) : 0 < E n ∧ E n ≤ 1 := by
    by_cases ht : n ∈ N
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
      rw [hb e he]
      exact hw.pos _ he
    · simp [E,localKind,ht]
  have hs (n) : A n ⊆ N.biUnion A := by
    by_cases ht : n ∈ N
    · exact fun v hv => Finset.mem_biUnion.mpr ⟨n,ht,hv⟩
    · simp [A,localKind,ht]
  have hm : ∀ᶠ i in atTop, ∀ n ∈ N, Good o d S R i (A n) :=
    (eventually_all_finset N).mpr (fun n _ => good _)
  have ht : ∀ᶠ i in atTop, ∀ n ∈ N, ∀ H : ℕ, d i = 2 * H * ℓ → Range H n :=
    (eventually_all_finset N).mpr (fun n _ => eventually_range h.periods hl n)
  filter_upwards [he,good (N.biUnion A),good ∅,hm,ht,h.periods.eventually (eventually_gt_atTop 0)]
    with i hi hg h0 hm ht hd
  obtain ⟨H,he⟩ := hi
  have hH : 1 ≤ H := by
    by_contra! hn
    have : H = 0 := by omega
    simp [this] at he
    linarith
  have hr := fun e he' => ht _ (hn e he') H he
  have hm' (n) : Good o d S R i (A n) := by
    by_cases hmem : n ∈ N
    · exact hm n hmem
    · simpa only [A,localKind,if_neg hmem] using h0
  obtain ⟨δ,hδ,hNice⟩ := nice_cells hl hw hr
  rw [← he] at hNice
  let r := fun e => R.r (A (c e))
  let B := fun e => R.B ℓ (A (c e)) (E (c e))
  have hu := unit_bound cell h hl hH he hw hr N A E ha hb hs hp hg hm'
  have ht := expand h hδ r B w [] hNice 1 zero_le_one (fun _ _ => R.pos _ _ _)
    (fun a hf => by rw [one_mul]; exact hu a hf)
  rw [one_mul,List.nil_append] at ht
  refine ht.trans (prod_le w (fun e _ => mul_nonneg (mul_nonneg (by norm_num) (R.pos _ _ _))
    (size_nonneg _ _)) ?_)
  intro e he'
  simp only [B,r,ha e he',hb e he']
  exact mul_le_mul_of_nonneg_right (R.le _ _ (hw.pos e he').1 (hw.pos e he').2) (size_nonneg _ _)

end WordN

/-- The finite-period estimate for words in cells of any admissible side. -/
theorem wordNode : WordNode := by
  intro cell V _ _ o d S h ℓ hl he
  obtain ⟨R,good⟩ := WordN.rates h
  exact ⟨R.constants ℓ,fun _ _ _ hw => WordN.bound cell h hl he good hw⟩

end
end TargetReconstruction.Periodic
