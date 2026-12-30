import TorusSum.Patch
import SchwartzKernel.Pieces
import LatticeDag.XiTransfer

/-! # Words with supports in the cube: linearity and signs -/

noncomputable section

open scoped SchwartzMap Topology
open GoT (Test Theory)
open LatticeGap.Xi (Word tests partialT SepP Rules Periodic varied)
open LatticeDag.Xi (WardP)

namespace TorusSum

variable {T : Theory} {d : ℝ} {ν : Word T.L → ℂ}

theorem apart_iff {x y : E} : LatticeGap.Xi.Apart d x y ↔ Off d x y := by
  refine forall_congr' fun k => ?_
  rw [Ne, PiLp.ext_iff, not_forall]
  rfl

theorem sep_cons {f : Test} {l : List Test} : SepP d (f :: l) ↔
    (HasCompactSupport f ∧ tsupport f ⊆ cube d ∧ ∀ g ∈ l, Away d (tsupport f) (tsupport g)) ∧ SepP d l := by
  have e (g : Test) : (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, LatticeGap.Xi.Apart d x y) ↔ Away d (tsupport f) (tsupport g) :=
    forall₂_congr fun _ _ => forall₂_congr fun _ _ => apart_iff
  unfold SepP
  rw [List.forall_mem_cons, List.pairwise_cons]
  simp only [e]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, f, g⟩; exact ⟨⟨a, b, f⟩, c, g⟩
  · rintro ⟨⟨a, b, f⟩, c, g⟩; exact ⟨⟨⟨a, b⟩, c⟩, f, g⟩

theorem sep_perm {l l' : List Test} (h : l.Perm l') (s : SepP d l) : SepP d l' :=
  ⟨fun f hf => s.1 f (h.mem_iff.2 hf), (h.pairwise_iff fun {_ _} q x hx y hy =>
    apart_iff.2 (apart_iff.1 (q y hy x hx)).symm).1 s.2⟩

theorem sep_congr {l l' : Word T.L} (s : SepP d (tests l)) (h : (tests l).Perm (tests l') := by simp [tests]) : SepP d (tests l') :=
  sep_perm h s

theorem sep_zero {l : List Test} (h : SepP d l) : SepP d ((0 : Test) :: l) :=
  sep_cons.2 ⟨⟨by
    have : ((0 : Test) : E → ℂ) = 0 := rfl
    rw [this]; exact HasCompactSupport.zero,
    SchwartzKernel.tsupport_zero_sub _, fun g _ x hx => (SchwartzKernel.tsupport_zero_sub ∅ hx).elim⟩, h⟩

theorem sep_comb {f g : Test} {l : List Test} (c : ℂ) (hf : SepP d (f :: l)) (hg : SepP d (g :: l)) : SepP d ((c • f + g) :: l) := by
  obtain ⟨⟨f1, f2, f3⟩, s⟩ := sep_cons.1 hf
  obtain ⟨⟨g1, g2, g3⟩, -⟩ := sep_cons.1 hg
  have cl : IsClosed (tsupport f ∪ tsupport g) := (isClosed_tsupport _).union (isClosed_tsupport _)
  have sub : tsupport (c • f + g) ⊆ tsupport f ∪ tsupport g :=
    (SchwartzKernel.suppIn _ cl).add_mem ((SchwartzKernel.suppIn _ cl).smul_mem c (x := f) Set.subset_union_left)
      (y := g) Set.subset_union_right
  refine sep_cons.2 ⟨⟨(f1.isCompact.union g1.isCompact).of_isClosed_subset (isClosed_tsupport _) sub,
    sub.trans (Set.union_subset f2 g2), fun h hh x hx => ?_⟩, s⟩
  exact (sub hx).elim (fun q => f3 h hh x q) fun q => g3 h hh x q

theorem sep_sum {ι : Type*} (s : Finset ι) (F : ι → Test) {l : List Test} (hl : SepP d l) (h : ∀ i ∈ s, SepP d (F i :: l)) :
    SepP d ((∑ i ∈ s, F i) :: l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact sep_zero hl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ← one_smul ℂ (F i)]
    exact sep_comb 1 (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

section
variable (R : Rules T (SepP d) ν)
include R

theorem label_zero {a b : Word T.L} {f : Test} (h : SepP d (tests (a ++ (0, f) :: b))) : ν (a ++ (0, f) :: b) = 0 := by
  have := R.label a b 0 0 1 f h
  simpa using this

theorem test_zero {b : Word T.L} {V : T.L} (h : SepP d (tests b)) : ν ((V, 0) :: b) = 0 := by
  have := R.test [] b V 1 0 0 (sep_zero h) (sep_zero h)
  simpa using this

theorem test_sum {ι : Type*} (s : Finset ι) (F : ι → Test) {l : Word T.L} (V : T.L) (hl : SepP d (tests l))
    (h : ∀ i ∈ s, SepP d (F i :: tests l)) : ν ((V, ∑ i ∈ s, F i) :: l) = ∑ i ∈ s, ν ((V, F i) :: l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact test_zero R hl
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, SepP d (F j :: tests l) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have := R.test [] l V 1 (F i) (∑ i ∈ s, F i) (h i (Finset.mem_insert_self i s)) (sep_sum s F hl h')
    rw [one_smul, one_mul] at this
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih h']
    exact this

theorem label_sum {ι : Type*} (s : Finset ι) (V : ι → T.L) {f : Test} {l : Word T.L} (h : SepP d (f :: tests l)) :
    ν ((∑ i ∈ s, V i, f) :: l) = ∑ i ∈ s, ν ((V i, f) :: l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact label_zero R (a := []) h
  | insert i s hi ih =>
    have := R.label [] l (V i) (∑ i ∈ s, V i) 1 f h
    rw [one_smul, one_mul] at this
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    exact this

end

/-! ## Parity -/

theorem par_par (V : T.L) : T.par (T.par V) = V := by
  have e : ((-1, -1) : GoT.SL2 × GoT.SL2) * (-1, -1) = 1 := by ext <;> simp
  change (T.rot (-1, -1) * T.rot (-1, -1)) V = V
  rw [← map_mul, e, map_one]; rfl

/-- All labels are replaced by their parity transforms. -/
def flip (l : Word T.L) : Word T.L := l.map fun p => (T.par p.1, p.2)

@[simp] theorem tests_flip (l : Word T.L) : tests (flip l) = tests l := by simp [tests, flip, Function.comp_def]

theorem flip_flip (l : Word T.L) : flip (flip l) = l := by simp [flip, Function.comp_def, par_par]

theorem split_parity (V : T.L) : ∃ A B : T.L, T.par A = A ∧ T.par B = -B ∧ V = A + B ∧ T.par V = A - B := by
  refine ⟨(2 : ℂ)⁻¹ • (V + T.par V), (2 : ℂ)⁻¹ • (V - T.par V), ?_, ?_, ?_, ?_⟩
  · rw [map_smul, map_add, par_par, add_comm]
  · rw [map_smul, map_sub, par_par, ← smul_neg, neg_sub]
  · module
  · module

section
variable (R : Rules T (SepP d) ν)
include R

theorem label_add {a b : Word T.L} {V W : T.L} {f : Test} (h : SepP d (tests (a ++ (V, f) :: b))) :
    ν (a ++ (V + W, f) :: b) = ν (a ++ (V, f) :: b) + ν (a ++ (W, f) :: b) := by
  have := R.label a b V W 1 f h
  rwa [one_smul, one_mul] at this

theorem label_sub {a b : Word T.L} {V W : T.L} {f : Test} (h : SepP d (tests (a ++ (V, f) :: b))) :
    ν (a ++ (V - W, f) :: b) = ν (a ++ (V, f) :: b) - ν (a ++ (W, f) :: b) := by
  have h' : SepP d (tests (a ++ (W, f) :: b)) := by simpa [tests] using h
  have := R.label a b W V (-1) f h'
  rw [show (-1 : ℂ) • W + V = V - W by module] at this
  rw [this]; ring

/-- An even label passes a word. -/
theorem move_even {V : T.L} (hV : T.par V = V) (f : Test) : ∀ (p a b : Word T.L), SepP d (tests (a ++ (V, f) :: (p ++ b))) →
    ν (a ++ (V, f) :: (p ++ b)) = ν (a ++ (p ++ (V, f) :: b))
  | [], _, _, _ => rfl
  | (W, g) :: p, a, b, h => by
    have h1 := R.even a (p ++ b) V W f g (by simpa using h) hV
    have h2 := move_even hV f p (a ++ [(W, g)]) b (sep_congr h (by simp [tests]; exact List.Perm.append_left _ (List.Perm.swap _ _ _)))
    simpa using h1.trans (by simpa using h2)

theorem swap_odd {V : T.L} (hV : T.par V = -V) (f : Test) (W : T.L) (g : Test) (a b : Word T.L)
    (h : SepP d (tests (a ++ (V, f) :: (W, g) :: b))) : ν (a ++ (V, f) :: (W, g) :: b) = ν (a ++ (T.par W, g) :: (V, f) :: b) := by
  obtain ⟨A, B, hA, hB, eW, eP⟩ := split_parity W
  have h' (U : T.L) : SepP d (tests (a ++ (U, g) :: (V, f) :: b)) :=
    sep_congr h (by simp [tests]; exact List.Perm.append_left _ (List.Perm.swap _ _ _))
  have h'' (U : T.L) : SepP d (tests ((a ++ [(V, f)]) ++ (U, g) :: b)) := by simpa [tests] using h
  have e1 := label_add R (W := B) (h'' A)
  have e2 := label_sub R (W := B) (h' A)
  have e3 := R.even a b A V g f (h' A) hA
  have e4 := R.odd a b V B f g (by simpa [tests] using h) hV hB
  simp only [List.append_assoc, List.singleton_append] at e1
  rw [eP, e2, eW, e1, e3, e4]; ring

/-- An odd label passes a word and transforms it. -/
theorem move_odd {V : T.L} (hV : T.par V = -V) (f : Test) : ∀ (p a b : Word T.L), SepP d (tests (a ++ (V, f) :: (p ++ b))) →
    ν (a ++ (V, f) :: (p ++ b)) = ν (a ++ (flip p ++ (V, f) :: b))
  | [], _, _, _ => rfl
  | (W, g) :: p, a, b, h => by
    have h1 := swap_odd R hV f W g a (p ++ b) (by simpa using h)
    have h2 := move_odd hV f p (a ++ [(T.par W, g)]) b (sep_congr h (by simp [tests]; exact List.Perm.append_left _ (List.Perm.swap _ _ _)))
    simpa [flip] using h1.trans (by simpa [flip] using h2)

end

end TorusSum
