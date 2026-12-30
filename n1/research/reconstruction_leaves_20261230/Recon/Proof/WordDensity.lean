import Recon.Stmt.Forms
import Recon.Proof.OneField
import Recon.Proof.WordBounded
import Mathlib.Analysis.Convolution

/-! # The node `WordDensity`

The marked field has the position `i : Fin (n + 1)`, so a configuration is `i.insertNth x y`: `x` for the marked field and
`y : Fin n → E4` for the others.
The density is the integral of the kernel over `y`. It is smooth where no marked point meets the supports of the others. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology Convolution
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon.Density

open WordSpaceForm Near Late

/-- All points: `x` at the position `i`, and the others. -/
abbrev ins {n : ℕ} (i : Fin (n + 1)) (x : E4) (y : Fin n → E4) : Fin (n + 1) → E4 := i.insertNth (α := fun _ => E4) x y

theorem ins_contDiff {n : ℕ} (i : Fin (n + 1)) : ContDiff ℝ ∞ fun p : E4 × (Fin n → E4) => ins i p.1 p.2 := by
  refine contDiff_pi.2 fun j => ?_
  refine Fin.succAboveCases i ?_ (fun j => ?_) j
  · simpa using contDiff_fst
  · simpa using (contDiff_apply ℝ E4 j).comp contDiff_snd

theorem ins_injective {n : ℕ} (i : Fin (n + 1)) {x : E4} {y : Fin n → E4} (hy : Function.Injective y) (hx : ∀ j, x ≠ y j) :
    Function.Injective (ins i x y) := by
  intro a b
  refine Fin.succAboveCases i ?_ (fun a => ?_) a <;> refine Fin.succAboveCases i ?_ (fun b => ?_) b
  · simp
  · simpa using hx b
  · simpa using fun e => hx a e.symm
  · simpa using fun e => hy e

/-- The integral over the marked point can be done last. -/
theorem integral_ins {n : ℕ} (i : Fin (n + 1)) {F : (Fin (n + 1) → E4) → ℂ} (hF : Integrable F) :
    ∫ a, F a = ∫ x : E4, ∫ y : Fin n → E4, F (ins i x y) := by
  have m := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E4) i).symm
  have t := (m.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF
  rw [← m.integral_comp' F]
  exact integral_prod _ t

theorem injective_open {k : ℕ} : IsOpen {x : Fin k → E4 | Function.Injective x} := by
  have e : {x : Fin k → E4 | Function.Injective x} = ⋂ i, ⋂ j, {x | i ≠ j → x i ≠ x j} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h i j n e => n (h e), fun h i j e => by_contra fun n => h i j n e⟩
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases h : i = j
  · simp [h]
  · simpa [h] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- An integral over a compact set of parameters is smooth. -/
theorem smooth_integral {n : ℕ} {s : Set E4} (hs : IsOpen s) {K : Set (Fin n → E4)} (hK : IsCompact K) {g : E4 → (Fin n → E4) → ℂ}
    (hz : ∀ x y, x ∈ s → y ∉ K → g x y = 0) (hg : ContDiffOn ℝ ∞ (fun p : E4 × (Fin n → E4) => g p.1 p.2) (s ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, g x y) s := by
  haveI : (volume : Measure (Fin n → E4)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  haveI : (volume : Measure (Fin n → E4)).IsNegInvariant := Measure.pi.isNegInvariant _
  have c := contDiffOn_convolution_right_with_param_comp (μ := (volume : Measure (Fin n → E4))) (n := ⊤) (ContinuousLinearMap.mul ℝ ℂ)
    (v := fun _ : E4 => (0 : Fin n → E4)) contDiffOn_const (f := fun _ => (1 : ℂ)) hs hK hz (locallyIntegrable_const 1) hg
  refine c.congr fun x _ => ?_
  simp only [convolution, ContinuousLinearMap.mul_apply', one_mul, zero_sub]
  exact (integral_neg_eq_self (g x) volume).symm

/-- The density for a marked position. -/
theorem marked {S : Schwinger} {G : Points} {o : Ops} (ax : PointClauses S G o) {n : ℕ} (i : Fin (n + 1)) (V : Fin (n + 1) → Label) (f : Fin n → Test)
    (cf : ∀ j, HasCompactSupport (f j)) {s : Set E4} (hs : IsOpen s)
    (inj : ∀ x ∈ s, ∀ y : Fin n → E4, (∀ j, y j ∈ tsupport (f j)) → Function.Injective (ins i x y)) :
    ∃ w : E4 → ℂ, ContDiffOn ℝ ∞ w s ∧
      ∀ h : Test, TimeOrdered (i.insertNth (α := fun _ => Test) h f) → S (n + 1) V (i.insertNth (α := fun _ => Test) h f) = ∫ x, h x * w x := by
  have zero (y : Fin n → E4) (hy : y ∉ Set.univ.pi fun j => tsupport (f j)) : ∏ j, f j (y j) = 0 := by
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
    obtain ⟨j, hj⟩ := hy
    exact Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_nmem_tsupport (f := f j) hj)
  have cK : IsCompact (Set.univ.pi fun j => tsupport (f j)) := isCompact_univ_pi cf
  refine ⟨fun x => ∫ y, G (n + 1) (ins i x y) V * ∏ j, f j (y j),
    smooth_integral hs cK (fun x y _ hy => by rw [zero y hy, mul_zero]) ?_, fun h t => ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, -⟩
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hy : y ∈ Set.univ.pi fun j => tsupport (f j)
    · have a : ContDiffAt ℝ ∞ (fun x => G (n + 1) x V) (ins i x y) :=
        (ax.smooth _ V).contDiffAt (injective_open.mem_nhds (inj x hx y fun j => hy j trivial))
      refine (a.comp (x, y) (ins_contDiff i).contDiffAt).mul (ContDiff.contDiffAt ?_)
      exact contDiff_prod fun j _ => ((f j).smooth ⊤).comp ((contDiff_apply ℝ E4 j).comp contDiff_snd)
    · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(cK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds (show (x, y) ∈ _ from hy)] with p hp
      rw [zero p.2 hp, mul_zero]
  · have int : Integrable fun x => G (n + 1) x V * ∏ j, i.insertNth (α := fun _ => Test) h f j (x j) := by
      have := One.integrable (ax.smooth _ V).continuousOn _ t.1 fun x hx => later_inj fun i j ij => t.2 i j ij _ (hx i trivial) _ (hx j trivial)
      simpa only [smul_eq_mul, mul_comm] using this
    rw [ax.kernel _ _ _ t, integral_ins i int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ring

/-- The letters of a list with one more letter in the middle. -/
theorem get_middle {A : Type} (l m : List A) (a : A) (e : l.length + m.length + 1 = (l ++ a :: m).length) (e' : l.length + m.length = (l ++ m).length)
    (j : Fin (l.length + m.length + 1)) : (l ++ a :: m).get (j.cast e) =
      (⟨l.length, by omega⟩ : Fin (l.length + m.length + 1)).insertNth (α := fun _ => A) a (fun j => (l ++ m).get (j.cast e')) j := by
  refine Fin.succAboveCases (⟨l.length, by omega⟩ : Fin (l.length + m.length + 1)) ?_ (fun j => ?_) j
  · simp
  · rw [Fin.insertNth_apply_succAbove]
    by_cases h : j.val < l.length
    · have : (Fin.succAbove ⟨l.length, by omega⟩ j).val = j.val := by simp [Fin.succAbove, Fin.lt_def, h]
      simp [this, List.getElem_append_left h]
    · have : (Fin.succAbove ⟨l.length, by omega⟩ j).val = j.val + 1 := by simp [Fin.succAbove, Fin.lt_def, h]
      have h' : l.length ≤ j.val := not_lt.mp h
      simp [this, List.getElem_append_right h', List.getElem_append_right (h'.trans (Nat.le_succ _)), Nat.succ_sub h']

end Recon.Density

namespace Recon

open Density WordSpaceForm Near Late

/-- **The node `WordDensity`.** -/
theorem wordDensity : WordDensity := by
  intro S G o ax V ε hε F F₁ F' L L₁ pF mF rF pL mL
  have late {l : Wd} (p : Positive l) (q) (hq : q ∈ shw (ε • e0) l) (x) (hx : x ∈ tsupport q.2) : ε < x 0 := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    have := p.2 r hr _ (sh_support hx)
    rw [PiLp.sub_apply, time_apply] at this; linarith
  obtain rfl := moved_eq mF
  obtain rfl := moved_eq mL
  obtain rfl := reflected_eq rF
  have pF₁ := shw_positive hε.le pF
  have pL₁ := shw_positive hε.le pL
  set K := rw' o (shw (ε • e0) F)
  set M := shw (ε • e0) L
  have early (q) (hq : q ∈ K) (x) (hx : x ∈ tsupport q.2) : x 0 < -ε := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hq)
    have := late pF r hr _ (refl_support _ x hx)
    rw [flip_zero] at this; linarith
  have od : Ordered (K ++ M) := ordered_append o pF₁ pL₁
  have e' : K.length + M.length = (K ++ M).length := by simp
  have t := timeOrdered od
  set f : Fin (K.length + M.length) → Test := fun j => ((K ++ M).get (j.cast e')).2 with hf
  have far (j) (x) (hx : x ∈ tsupport (f j)) : ε < |x 0| := by
    rcases List.mem_append.1 ((K ++ M).get_mem (j.cast e')) with h | h
    · exact lt_abs.2 (.inr (by linarith [early _ h x hx]))
    · exact lt_abs.2 (.inl (late pL _ h x hx))
  let i : Fin (K.length + M.length + 1) := ⟨K.length, by omega⟩
  obtain ⟨w, sw, hw⟩ := marked ax.points i (i.insertNth (α := fun _ => Label) V fun j => ((K ++ M).get (j.cast e')).1) f
    (fun j => t.1 (j.cast e')) (s := {x | |x 0| < ε}) (isOpen_lt (by fun_prop) continuous_const) fun x hx y hy =>
      ins_injective i (later_inj fun a b ab => t.2 (a.cast e') (b.cast e') ab _ (hy a) _ (hy b)) fun j e =>
        absurd (far j _ (hy j)) (by rw [← e]; exact not_lt.2 (le_of_lt hx))
  refine ⟨w, sw, fun h ch hh => ?_⟩
  have ol : Ordered (K ++ (V, h) :: M) := by
    have a := List.pairwise_append.1 od.2
    refine ⟨fun p hp => ?_, List.pairwise_append.2 ⟨a.1, List.pairwise_cons.2 ⟨fun p hp x hx y hy => ?_, a.2.1⟩, fun p hp q hq x hx y hy => ?_⟩⟩
    · rcases List.mem_append.1 hp with hp | hp
      · exact od.1 p (List.mem_append_left _ hp)
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ch
        · exact od.1 p (List.mem_append_right _ hp)
    · exact (abs_lt.1 (hh x hx)).2.trans (late pL p hp y hy)
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact (early p hp x hx).trans (abs_lt.1 (hh y hy)).1
      · exact a.2.2 p hp q hq x hx y hy
  have e : K.length + M.length + 1 = (K ++ (V, h) :: M).length := by simp; omega
  have g1 (j) : ((K ++ (V, h) :: M).get (j.cast e)).1 = i.insertNth (α := fun _ => Label) V (fun j => ((K ++ M).get (j.cast e')).1) j := by
    rw [get_middle K M (V, h) e e' j]
    refine Fin.succAboveCases i ?_ (fun j => ?_) j <;> simp [i]
  have g2 (j) : ((K ++ (V, h) :: M).get (j.cast e)).2 = i.insertNth (α := fun _ => Test) h f j := by
    rw [get_middle K M (V, h) e e' j]
    refine Fin.succAboveCases i ?_ (fun j => ?_) j <;> simp [i, hf]
  have tl := timeOrdered ol
  rw [val_length _ e, funext g1, funext g2]
  refine hw h ?_
  rw [← funext g2]
  exact ⟨fun j => tl.1 (j.cast e), fun a b ab => tl.2 (a.cast e) (b.cast e) ab⟩

example : WordDensity := wordDensity

end Recon
