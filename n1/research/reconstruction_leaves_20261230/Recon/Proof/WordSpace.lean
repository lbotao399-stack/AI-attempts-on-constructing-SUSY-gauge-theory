import LatticeDag.FieldNodes
import XuGap.OriginalU05OSCompletion851

/-!
# The leaf `WordSpace`

The form `⟨F, K⟩ = val S (F' ++ K)` on finite combinations of positive words is Hermitian and positive. The merged
`originalU05OSCompletion851` completes it.
-/

noncomputable section

open scoped ComplexConjugate SchwartzMap InnerProductSpace
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap
open LatticeDag LatticeDag.FieldNodes

namespace Recon
namespace WordSpaceForm

/-! ### Reflected words -/

/-- `flip` as a continuous linear equivalence. -/
def flipL : E4 ≃L[ℝ] E4 :=
  (LinearEquiv.ofInvolutive
    ({ toFun := FieldNodes.flip
       map_add' := fun x y => by ext μ; simp [FieldNodes.flip]; ring
       map_smul' := fun c x => by ext μ; simp [FieldNodes.flip]; ring } : E4 →ₗ[ℝ] E4) flip_flip).toContinuousLinearEquiv

/-- The reflected test function `x ↦ conj (h (flip x))`. -/
def refl (h : Test) : Test := FieldNodes.cj (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ flipL h)

theorem refl_apply (h : Test) (x : E4) : refl h x = conj (h (flip x)) := rfl

theorem refl_refl (h : Test) : refl (refl h) = h := by
  ext x; simp [refl_apply, flip_flip]

theorem refl_support (h : Test) : ∀ x ∈ tsupport (refl h), flip x ∈ tsupport h := fun _ hx =>
  closure_mono (Function.support_comp_subset (g := (starRingEnd ℂ : ℂ → ℂ)) (map_zero _) h)
    (tsupport_preimage ((starRingEnd ℂ : ℂ → ℂ) ∘ h) flip_continuous hx)

theorem refl_compact {h : Test} (c : HasCompactSupport h) : HasCompactSupport (refl h) :=
  (c.comp_homeomorph flipL.toHomeomorph).comp_left (g := (starRingEnd ℂ : ℂ → ℂ)) (map_zero _)

/-- The reflected word. -/
def rw' (o : Ops) (l : Wd) : Wd := (l.map fun p => (o.star p.1, refl p.2)).reverse

theorem reflected (o : Ops) (l : Wd) : Reflected o l (rw' o l) := by
  rw [Reflected, rw', List.reverse_reverse, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun p _ => ⟨rfl, fun x => by rw [refl_apply, flip_flip]⟩

/-- The reflected word is unique. -/
theorem reflected_eq {o : Ops} {l l' : Wd} (h : Reflected o l l') : l' = rw' o l := by
  rw [rw', ← List.reverse_eq_iff, eq_comm, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
  refine h.imp fun p q hq => Prod.ext hq.1.symm (SchwartzMap.ext fun x => ?_)
  rw [refl_apply, ← hq.2, flip_flip]

theorem rw_append (o : Ops) (l m : Wd) : rw' o (l ++ m) = rw' o m ++ rw' o l := by simp [rw']

theorem rw_rw (o : Ops) (l : Wd) : rw' o (rw' o l) = l.map fun p => (o.star (o.star p.1), p.2) := by
  simp [rw', List.map_reverse, Function.comp_def, refl_refl]

/-- A reflected positive word before a positive word is ordered. -/
theorem ordered_append (o : Ops) {F K : Wd} (hF : Positive F) (hK : Positive K) : Ordered (rw' o F ++ K) := by
  have neg : ∀ p ∈ rw' o F, ∀ x ∈ tsupport p.2, x 0 < 0 := by
    intro p hp x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    have := hF.2 q hq _ (refl_support _ x hx)
    rw [flip_zero] at this; linarith
  refine ⟨fun p hp => ?_, List.pairwise_append.2 ⟨?_, hK.1.2, fun p hp q hq x hx y hy =>
    (neg p hp x hx).trans (hK.2 q hq y hy)⟩⟩
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
      exact refl_compact (hF.1.1 q hq)
    · exact hK.1.1 p hp
  · rw [rw', List.pairwise_reverse, List.pairwise_map]
    refine hF.1.2.imp fun {p q} h x hx y hy => ?_
    have := h _ (refl_support _ y hy) _ (refl_support _ x hx)
    rw [flip_zero, flip_zero] at this; linarith

/-! ### Null labels -/

section
variable {S : Schwinger} {G : Points} {o : Ops}

/-- At different points only the class of a label modulo `null G` matters. -/
theorem points_congr {k : ℕ} {x : Fin k → E4} (hx : Function.Injective x) (V V' : Fin k → Label)
    (h : ∀ j, V j - V' j ∈ null G) : G k x V = G k x V' := by
  classical
  suffices ∀ s : Finset (Fin k), G k x (s.piecewise V V') = G k x V' by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.piecewise_insert, ← ih, ← sub_eq_zero]
    nth_rw 2 [← Function.update_eq_self j (s.piecewise V V')]
    rw [← (G k x).map_update_sub, Finset.piecewise_eq_of_not_mem _ _ _ hj]
    exact h j k j _ x hx

theorem smeared_congr (h : PointClauses S G o) {k : ℕ} (V V' : Fin k → Label) {f : Fin k → Test} (hf : TimeOrdered f)
    (n : ∀ j, V j - V' j ∈ null G) : S k V f = S k V' f := by
  rw [h.kernel k V f hf, h.kernel k V' f hf]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change G k x V * _ = G k x V' * _
  by_cases z : ∏ j, f j (x j) = 0
  · rw [z, mul_zero, mul_zero]
  · have s (j) : x j ∈ tsupport (f j) := subset_tsupport _ (Finset.prod_ne_zero_iff.mp z j (Finset.mem_univ j))
    rw [points_congr (fun i j e => ?_) V V' n]
    by_contra ne
    rcases lt_or_gt_of_ne ne with l | l
    · have := hf.2 _ _ l _ (s i) _ (s j); rw [e] at this; exact lt_irrefl _ this
    · have := hf.2 _ _ l _ (s j) _ (s i); rw [e] at this; exact lt_irrefl _ this

theorem val_length (l : Wd) {n : ℕ} (e : n = l.length) :
    val S l = S n (fun j => (l.get (j.cast e)).1) fun j => (l.get (j.cast e)).2 := by subst e; rfl

theorem timeOrdered {l : Wd} (h : Ordered l) : TimeOrdered fun j => (l.get j).2 :=
  ⟨fun j => h.1 _ (l.get_mem j), fun i j ij => List.pairwise_iff_get.1 h.2 i j ij⟩

/-- Labels of an ordered word may be changed by null labels. -/
theorem val_map (h : PointClauses S G o) {l : Wd} (hl : Ordered l) (u : Label → Label) (n : ∀ V, u V - V ∈ null G) :
    val S (l.map fun p => (u p.1, p.2)) = val S l := by
  rw [val_length (l.map _) (List.length_map _).symm]
  simp only [List.get_eq_getElem, List.getElem_map, Fin.coe_cast]
  exact smeared_congr h _ _ (timeOrdered hl) fun j => n _

/-! ### The form -/

/-- The matrix of the form is Hermitian. -/
theorem herm (h : Axioms S G o) {F K : Wd} (hF : Positive F) (hK : Positive K) :
    conj (val S (rw' o K ++ F)) = val S (rw' o F ++ K) := by
  classical
  rw [← h.refl.real _ _ (ordered_append o hK hF) (reflected o _), rw_append, rw_rw]
  -- compare the labels position by position
  have e := ordered_append o hF hK
  have a : (rw' o F ++ K.map fun p => (o.star (o.star p.1), p.2)).length = (rw' o F ++ K).length := by simp
  rw [val_length _ a.symm]
  have key : ∀ j : Fin (rw' o F ++ K).length,
      ((rw' o F ++ K.map fun p => (o.star (o.star p.1), p.2)).get (j.cast a.symm)).2 = ((rw' o F ++ K).get j).2 ∧
      ((rw' o F ++ K.map fun p => (o.star (o.star p.1), p.2)).get (j.cast a.symm)).1 - ((rw' o F ++ K).get j).1
        ∈ null G := by
    intro j
    simp only [List.get_eq_getElem, Fin.coe_cast, List.getElem_append, List.getElem_map]
    split
    · exact ⟨rfl, by rw [sub_self]; exact zero_mem _⟩
    · exact ⟨rfl, h.refl.star_star _⟩
  simp only [fun j => (key j).1]
  exact smeared_congr h.points _ _ (timeOrdered e) fun j => (key j).2

/-- Positive words. -/
abbrev PWd := {F : Wd // Positive F}

/-- The form on finite combinations of positive words. -/
def ip (S : Schwinger) (o : Ops) (x y : PWd →₀ ℂ) : ℂ :=
  x.sum fun F a => y.sum fun K b => conj a * b * val S (rw' o F.1 ++ K.1)

theorem ip_nonneg (h : Axioms S G o) (x : PWd →₀ ℂ) : 0 ≤ (ip S o x x).re := by
  let e := x.support.equivFin.symm
  have := h.refl.positive _ (fun i => x (e i)) (fun i => (e i).1.1) (fun i => rw' o (e i).1.1)
    (fun i => (e i).1.2) fun i => reflected o _
  convert this using 2
  rw [ip, Finsupp.sum, form, ← Finset.sum_coe_sort, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum, ← Finset.sum_coe_sort, ← e.sum_comp]

/-- The positive form of reflection positivity. -/
def core (h : Axioms S G o) : PreInnerProductSpace.Core ℂ (PWd →₀ ℂ) where
  inner := ip S o
  conj_inner_symm x y := by
    change conj (ip S o y x) = ip S o x y
    simp only [ip, Finsupp.sum, map_sum, map_mul, conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun K _ => ?_
    rw [herm h F.2 K.2, mul_comm (y K)]
  re_inner_nonneg := ip_nonneg h
  add_left x y z := by
    refine Finsupp.sum_add_index' (fun F => by simp) fun F a b => ?_
    simp only [map_add, add_mul, Finsupp.sum_add]
  smul_left x y r := by
    change ip S o (r • x) y = conj r * ip S o x y
    rw [ip, Finsupp.sum_smul_index' fun F => by simp, ip, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun F _ => ?_
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun K _ => ?_
    simp only [smul_eq_mul, map_mul, mul_assoc]

theorem ip_single (F K : PWd) : ip S o (.single F 1) (.single K 1) = val S (rw' o F.1 ++ K.1) := by
  simp [ip]

end
end WordSpaceForm

open WordSpaceForm

/-- The Hilbert space of the classes of words at positive times exists. -/
theorem wordSpace : WordSpace := by
  classical
  intro S G o h
  obtain ⟨H, ng, is, cs, read, dr, inn, -⟩ := XuGap.NativeSchwartz.originalU05OSCompletion851 (core h)
  let cls : Wd → H := fun F => if p : Positive F then read (.single ⟨F, p⟩ 1) else 0
  have cls_eq (F : PWd) : cls F.1 = read (.single F 1) := dif_pos F.2
  refine ⟨@Space.mk S o H ng is cs cls (fun F F' K hF hK r => ?_) (dr.mono ?_)⟩
  · rw [reflected_eq r, cls_eq ⟨F, hF⟩, cls_eq ⟨K, hK⟩, inn]
    exact ip_single _ _
  · rintro _ ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single F a =>
      rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, ← cls_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F.1, F.2, rfl⟩)

example : LatticeDag.FieldNodes.WordSpace := wordSpace

end Recon
