import ProductPSD

/-! A separated-block factorization theorem from the anchored exponential
coefficient law, not from assumed E factorization. In the graded nilpotent
exponential of an even positive-degree D, each coefficient is the sum over
partitions into nonempty even D blocks. Anchor the first position's block;
the remaining partition has coefficient E on the retained ordered sublist.
The law below is this coefficient recurrence. The link to the physical
limiting exp(D) coefficients remains a source identity, not a theorem that
those physical quantities have already been constructed. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Subset

variable {L : Type}

def AnchoredExpLaw (grade : L → Bool) (D E : List L → ℂ) : Prop :=
  E [] = 1 ∧ ∀ a w, E (a::w) = ((splits grade w).map (fun p =>
      p.sign * D (a::p.removed) * E p.kept)).sum

/-- Every empty-removed mask is unique: keep the entire list, sign one.
This identity counts actual masks including repeated/equal letters. -/
lemma sum_emptyRemoved (grade : L → Bool) (v : List L) (F : Split L → ℂ) :
    ((splits grade v).map (fun p => if p.removed = [] then F p else 0)).sum =
      F ⟨[],v,1⟩ := by
  induction v generalizing F with
  | nil => simp [splits]
  | cons a v ih =>
    simp only [splits,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    have hz : ((splits grade v).map (fun p => if (removeHead a p).removed = [] then F (removeHead a p) else 0)).sum = 0 := by
      simp [removeHead]
    rw [hz,zero_add]
    have he : ((splits grade v).map (fun p => if (keepHead grade a p).removed = [] then F (keepHead grade a p) else 0)).sum =
        ((splits grade v).map (fun p => if p.removed = [] then F (keepHead grade a p) else 0)).sum := rfl
    rw [he,ih]
    simp [keepHead]

/-- E for an even positive-degree exponent is itself even. The proof uses
actual ordered removal and conserved odd count. -/
theorem anchored_even (grade : L → Bool) (D E : List L → ℂ)
    (hE : AnchoredExpLaw grade D E)
    (hD : ∀ w, D w ≠ 0 → Even (oddCount grade w)) (w : List L) :
    E w ≠ 0 → Even (oddCount grade w) := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    cases w with
    | nil => simp
    | cons a w =>
      intro he
      by_contra hodd
      apply he
      rw [hE.2]
      have hz : ((splits grade w).map (fun p => p.sign * D (a::p.removed) * E p.kept)) =
          (splits grade w).map (fun _ => (0:ℂ)) := by
        apply List.map_congr_left
        intro p hp
        by_cases hd : D (a::p.removed) = 0
        · simp [hd]
        by_cases hek : E p.kept = 0
        · simp [hek]
        have hlen : p.kept.length < (a::w).length := by
          have := (split_sublists grade w p hp).2.length_le
          simp only [List.length_cons]; omega
        have hr := hD _ hd
        have hk := ih p.kept hlen hek
        have hs := split_grade grade w p hp
        have hsum : oddCount grade (a::p.removed) + oddCount grade p.kept = oddCount grade (a::w) := by
          simp only [oddCount_cons]; omega
        exact (hodd (hsum ▸ hr.add hk)).elim
      rw [hz]
      simp

/-- Separated blocks: if D has no coefficient joining a nonempty sublist of
each block, the anchored exp(D) coefficient factors. This does not assume any
factorization of E, and accounts for all positional masks. -/
theorem anchored_factor (grade : L → Bool) (D E : List L → ℂ)
    (law : AnchoredExpLaw grade D E) (u v : List L)
    (hD : ∀ p q : List L, p.Sublist u → q.Sublist v → p ≠ [] → q ≠ [] → D (p++q) = 0) :
    E (u++v) = E u * E v := by
  induction u using (measure List.length).wf.induction with
  | h u ih =>
    cases u with
    | nil => simp [law.1]
    | cons a w =>
      rw [List.cons_append,law.2 a (w++v),splits_append,sum_flatMap_map,law.2 a w,← List.sum_map_mul_right]
      congr 1
      apply List.map_congr_left
      intro p hp
      rw [List.map_map]
      let F : Split L → ℂ := fun q => (join grade p q).sign *
        D (a::(join grade p q).removed) * E (join grade p q).kept
      change ((splits grade v).map F).sum = _
      have hfilter : (splits grade v).map F = (splits grade v).map
          (fun q => if q.removed = [] then F q else 0) := by
        apply List.map_congr_left
        intro q hq
        by_cases hq0 : q.removed = []
        · simp [hq0]
        · have hzero := hD (a::p.removed) q.removed
            ((split_sublists grade w p hp).1.cons_cons a)
            (split_sublists grade v q hq).1 (by simp) hq0
          have he : D (a::(p.removed ++ q.removed)) = 0 := hzero
          simp [F,join,hq0,he]
      rw [hfilter,sum_emptyRemoved]
      simp only [F,join,List.append_nil,oddCount_nil,cross_zero_right,mul_one]
      have hlen : p.kept.length < (a::w).length := by
        have := (split_sublists grade w p hp).2.length_le
        simp only [List.length_cons]; omega
      have hDs : ∀ b c : List L, b.Sublist p.kept → c.Sublist v → b ≠ [] → c ≠ [] → D (b++c) = 0 := by
        intro b c hb hc hb0 hc0
        exact hD b c (hb.trans ((split_sublists grade w p hp).2.cons a)) hc hb0 hc0
      rw [ih p.kept hlen hDs]
      ring

#print axioms sum_emptyRemoved
#print axioms anchored_even
#print axioms anchored_factor
end Step17Prep.Subset

namespace Step17Prep.Product
open Step18.Canonical Step17Prep.Subset YM.Analysis
open scoped Topology SchwartzMap

/-- All actual single-position profiles in one list are disjoint in support
from each profile in the other. Internal coincidences are not excluded. -/
def DisjointProfiles (p q : List Letter) : Prop :=
  ∀ a ∈ p, ∀ b ∈ q, Disjoint (tsupport a.test) (tsupport b.test)

/-- The physical connected exponent has no coefficient spanning disjoint
supports. This is the diagonal-support property of the actual exponent D,
not already a factorization of its exponential E. -/
def DiagonalExponent (D : List Letter → ℂ) : Prop :=
  ∀ p q, p ≠ [] → q ≠ [] → DisjointProfiles p q → D (p++q) = 0

/-- Physical reflection sends the actual singleton profile into the negative
half, including its complex phase. -/
theorem reflectLetter_negative (axis : Fin 4) (u : ℝ) (a : Letter)
    (ha : Letter.Positive axis u a) :
    ∀ x ∈ tsupport (reflectLetter axis u a).test, x 0 axis < u := by
  let w : Word := ⟨1,fun _ => a.label,a.test⟩
  have hw : w.Positive axis u := by
    intro x hx j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact ha x hx
  intro x hx
  have hsub : x ∈ tsupport (reflectedTest axis u a.test) := by
    change x ∈ tsupport (⇑(reflectPhase axis a.label • reflectedTest axis u a.test)) at hx
    have he : (⇑(reflectPhase axis a.label • reflectedTest axis u a.test) : Configuration 1 → ℂ) =
      fun y => reflectPhase axis a.label • reflectedTest axis u a.test y := by funext y; simp
    rw [he] at hx
    exact tsupport_smul_subset_right (fun _ => reflectPhase axis a.label) (reflectedTest axis u a.test) hx
  exact reflectedTest_negative w axis u hw x hsub 0

/-- Actual strict-half words have disjoint reflected/positive profiles,
regardless of their within-half support overlaps. -/
theorem oppositeProfiles_disjoint {axis : Fin 4} {u : ℝ} (w v : Half axis u) :
    DisjointProfiles (reflectList (reflectLetter axis u) w.val) v.val := by
  intro a ha b hb
  unfold reflectList at ha
  obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
  have ha'' : a' ∈ w.val := List.mem_reverse.mp ha'
  apply Set.disjoint_left.2
  intro x hx hy
  have hneg := reflectLetter_negative axis u a' (w.property a' ha'') x hx
  have hpos := v.property b hb x hy
  linarith

/-- A physical connected exponent with full-diagonal support and satisfying
the anchored exponential coefficient identity yields the exact `factorE`
input of the existing product (9) consumer, for all actual opposite-half
subwords. No E factorization premise remains. -/
theorem actualFactorE {axis : Fin 4} {u : ℝ} (D E : List Letter → ℂ)
    (hD : DiagonalExponent D) (law : AnchoredExpLaw grade D E)
    (w v : Half axis u) (p q : List Letter)
    (hp : p.Sublist (reflectList (reflectLetter axis u) w.val)) (hq : q.Sublist v.val) :
    E (p++q) = E p * E q := by
  apply anchored_factor grade D E law
  intro p' q' hp' hq' hp0 hq0
  apply hD p' q' hp0 hq0
  intro a ha b hb
  exact oppositeProfiles_disjoint w v a (hp.subset (hp'.subset ha)) b (hq.subset (hq'.subset hb))

/-- Final product-profile positivity with evenness and disjoint scalar
factorization derived from the actual exponent's anchored coefficient law.
The physical D and its diagonal support/grade, anchored coefficient law,
reflection of E and source convolution are the remaining source obligations. -/
theorem actualProductPSD_ofExponent (S S' : Hierarchy) (axis : Fin 4) (u : ℝ)
    (D E : List Letter → ℂ)
    (hpos : NNKernel (halfGram S actualJointTensor targetLabelReflection axis u))
    (hconv : ProductScalarConvolution S S' E)
    (hD : DiagonalExponent D)
    (evenD : ∀ z, D z ≠ 0 → Even (oddCount grade z))
    (law : AnchoredExpLaw grade D E)
    (reflectE : ∀ z, E (reflectList (reflectLetter axis u) z) = star (E z)) :
    NNKernel (fun w v : Half axis u =>
      halfGram S' actualJointTensor targetLabelReflection axis u (toHalf w) (toHalf v)) :=
  actualProductPSD S S' axis u E hpos hconv (anchored_even grade D E law evenD)
    reflectE (actualFactorE D E hD law)

#print axioms reflectLetter_negative
#print axioms oppositeProfiles_disjoint
#print axioms actualFactorE
#print axioms actualProductPSD_ofExponent
end Step17Prep.Product
