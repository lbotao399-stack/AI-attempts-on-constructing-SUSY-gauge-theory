import TargetBareCloverLiteralRadialCoreUltra432
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.Module

/-! Isolated literal declaration split of the original target 26
oriented bare reference, six spin pairs, and central exterior readers.
Every copied declaration is source-hash recorded. This split is not
coimported with full Paper.Target / TargetReconstruction bare graph.
-/
namespace Paper
open Matrix Complex
noncomputable section
inductive Field
  | bilinear (upper : Bool)
  | strength (ρ σ α : Fin 4)
  deriving DecidableEq, Fintype

end
end Paper
namespace TargetReconstruction
open Matrix Complex Paper
noncomputable section
abbrev Gluinos := ExteriorAlgebra ℂ (Point × Fin 4 × Fin 3 →₀ ℂ)

def bareGluino (q : Point × Fin 4 × Fin 3) : Gluinos := ExteriorAlgebra.ι ℂ (Finsupp.single q 1)

def letters : Set (Links → Gluinos) :=
  Set.range (fun (e : (Point × Fin 4) × Fin 2 × Fin 2) (U : Links) => algebraMap ℂ Gluinos ((U e.1).val e.2.1 e.2.2)) ∪ Set.range fun q (_ : Links) => bareGluino q

def Bare : Subalgebra ℂ (Links → Gluinos) := Algebra.adjoin ℂ letters

abbrev unit (l : Field) : Field → ℂ := Pi.single l 1

end
namespace BareTurned
open Matrix Complex Paper
noncomputable section
def entry (e : Point × Fin 4) (a b : Fin 2) (U : Links) : Gluinos :=
  algebraMap ℂ Gluinos ((U e).val a b)

lemma entry_mem (e : Point × Fin 4) (a b : Fin 2) : entry e a b ∈ Bare :=
  Algebra.subset_adjoin (Or.inl ⟨(e,a,b),rfl⟩ : entry e a b ∈ letters)

lemma inv_entry_mem (e : Point × Fin 4) (a b : Fin 2) :
    (fun U : Links => algebraMap ℂ Gluinos (((U e)⁻¹).val a b)) ∈ Bare := by
  simp only [inv_link, Matrix.adjugate_fin_two]
  fin_cases a <;> fin_cases b
  · exact entry_mem e 1 1
  · change (fun U : Links => algebraMap ℂ Gluinos (-(U e).val 0 1)) ∈ Bare
    simp only [map_neg]
    exact Bare.neg_mem (entry_mem e 0 1)
  · change (fun U : Links => algebraMap ℂ Gluinos (-(U e).val 1 0)) ∈ Bare
    simp only [map_neg]
    exact Bare.neg_mem (entry_mem e 1 0)
  · exact entry_mem e 0 0

end
end BareTurned
end TargetReconstruction
namespace TargetLabelMotion
open TargetReconstruction Paper Matrix Complex
noncomputable section
def oriented : Field → Prop
  | .bilinear _ => True
  | .strength ρ σ _ => ρ < σ

instance : DecidablePred oriented := fun l => by cases l <;> unfold oriented <;> infer_instance
theorem count : Fintype.card {l : Field // oriented l} = 26 := by decide

def symmetric (u : Field → ℂ) : Prop :=
  (∀ r, u (.bilinear r) = 0) ∧ ∀ ρ σ α, u (.strength ρ σ α) = u (.strength σ ρ α)

abbrev Index := {l : Field // oriented l}

def expand (a : Index → ℂ) : Field → ℂ := ∑ l, a l • unit l

def reduce (u : Field → ℂ) (l : Index) : ℂ :=
  match l.val with
  | .bilinear b => u (.bilinear b)
  | .strength ρ σ α => u (.strength ρ σ α) - u (.strength σ ρ α)

theorem at_index (a : Index → ℂ) (l : Index) : expand a l.val = a l := by
  rw [expand, Finset.sum_apply, Finset.sum_eq_single l]
  · simp [unit]
  · intro k _ ne
    have e : l.val ≠ k.val := fun h => ne (Subtype.ext h.symm)
    simp [unit,e]
  · simp

theorem outside (a : Index → ℂ) (l : Field) (n : ¬ oriented l) : expand a l = 0 := by
  rw [expand,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  have e : l ≠ k.val := by rintro rfl; exact n k.property
  simp [unit,e]

theorem exchange (u : Field → ℂ) (ρ σ α : Fin 4) (lt : ρ < σ) :
    (u - expand (reduce u)) (.strength ρ σ α) = (u - expand (reduce u)) (.strength σ ρ α) := by
  have e := at_index (reduce u) ⟨.strength ρ σ α,lt⟩
  change expand (reduce u) (.strength ρ σ α) =
    u (.strength ρ σ α) - u (.strength σ ρ α) at e
  rw [Pi.sub_apply,Pi.sub_apply,e,outside _ _ (show ¬ oriented (.strength σ ρ α) from not_lt.mpr lt.le)]
  ring

theorem remainder (u : Field → ℂ) : symmetric (u - expand (reduce u)) := by
  constructor
  · intro r
    have e := at_index (reduce u) ⟨.bilinear r,trivial⟩
    change expand (reduce u) (.bilinear r) = u (.bilinear r) at e
    rw [Pi.sub_apply,e,sub_self]
  · intro ρ σ α
    rcases lt_trichotomy ρ σ with l | l | l
    · exact exchange u ρ σ α l
    · rw [l]
    · exact (exchange u σ ρ α l).symm

end
end TargetLabelMotion
namespace TargetFree
open TargetLabelMotion TargetReconstruction Paper Matrix Complex
noncomputable section
abbrev Axis := Fin 4

abbrev Plane := {i : Axis × Axis // i.1 < i.2}

def letter (i : Axis) (a : Fin 3) : Bare :=
  ⟨fun _ => bareGluino (0,i,a),Algebra.subset_adjoin (Or.inr ⟨(0,i,a),rfl⟩)⟩

def spinPair (u : Plane) : Bare :=
  ∑ a, letter u.val.1 a * letter u.val.2 a

variable {n : ℕ+} (x : Lattice n) (U : GaugeField (n*2))

def chirality (b : Bool) : Plane :=
  if b then ⟨(0,1),by decide⟩ else ⟨(2,3),by decide⟩

end
end TargetFree
namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
open TargetFree TargetLabelMotion Matrix Complex
open scoped Classical ComplexConjugate
noncomputable section
def polynomial (f : Links → ℂ) : Prop :=
  (fun U => algebraMap ℂ Gluinos (f U)) ∈ Bare

theorem constant (c : ℂ) : polynomial (fun _ => c) :=
  Bare.algebraMap_mem c

theorem times {f h : Links → ℂ} (hf : polynomial f) (hh : polynomial h) :
    polynomial (fun U => f U * h U) := by
  unfold polynomial
  simp only [map_mul]
  exact Bare.mul_mem hf hh

theorem total {α : Type} [Fintype α] {f : α → Links → ℂ} (h : ∀ i, polynomial (f i)) :
    polynomial (fun U => ∑ i, f i U) := by
  have hs := Bare.sum_mem (t := Finset.univ)
    (f := fun i U => algebraMap ℂ Gluinos (f i U)) (fun i _ => h i)
  unfold polynomial
  simp only [map_sum]
  convert hs using 1
  ext U
  simp only [Finset.sum_apply]

def coordinates (f : Links → SU2) : Prop :=
  ∀ a b, polynomial (fun U => (f U).val a b)

theorem product {f h : Links → SU2} (hf : coordinates f) (hh : coordinates h) :
    coordinates (fun U => f U * h U) := by
  intro a b
  change polynomial (fun U => ((f U).val * (h U).val) a b)
  simp only [Matrix.mul_apply]
  exact total (fun i => times (hf a i) (hh i b))

theorem observes {f : Links → SU2} (hf : coordinates f) (a : Fin 3) :
    polynomial (fun U => signal a (f U)) := by
  simp only [signal,div_eq_mul_inv,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact times (total fun i => total fun j => times (constant (pauli a i j)) (hf j i))
    (constant _)

theorem edged (y : Point) (i : Fin 4) (s : Bool) :
    coordinates (fun U => edge U y i s) := by
  intro a b
  cases s
  · exact inv_entry_mem (y - Pi.single i 1,i) a b
  · exact entry_mem (y,i) a b

theorem reversed (y : Point) (i : Fin 4) (s : Bool) :
    coordinates (fun U => (edge U y i s)⁻¹) := by
  intro a b
  cases s
  · simp only [edge,Bool.false_eq_true,if_false,inv_inv]
    exact entry_mem (y - Pi.single i 1,i) a b
  · exact inv_entry_mem (y,i) a b

set_option maxHeartbeats 1200000 in
theorem coordinates_face (i j : Fin 4) (s t : Bool) :
    coordinates (fun U => face U i j s t) := by
  simp only [face,path,_root_.mul_inv_rev]
  exact product (product (edged _ _ _) (edged _ _ _))
    (product (reversed _ _ _) (reversed _ _ _))

def faceScalar (i j : Fin 4) (s t : Bool) (a : Fin 3) : Bare :=
  ⟨fun U => algebraMap ℂ Gluinos (signal a (face U i j s t)),
    observes (coordinates_face i j s t) a⟩

theorem faceScalar_apply (i j : Fin 4) (s t : Bool) (a : Fin 3) (U : Links) :
    (faceScalar i j s t a).val U =
      algebraMap ℂ Gluinos (signal a (face U i j s t)) := rfl

theorem clover_poly (i j : Fin 4) (a : Fin 3) :
    polynomial (fun U => clover U i j a) := by
  simp only [average,div_eq_mul_inv]
  exact times (total fun s => total fun t =>
    times (constant _) (observes (coordinates_face i j s t) a)) (constant _)

def evaluate (U : Links) : Bare →ₐ[ℂ] Gluinos :=
  (Pi.evalAlgHom ℂ (fun _ : Links => Gluinos) U).comp Bare.val

theorem read_letter (U : Links) (i : Fin 4) (a : Fin 3) :
    evaluate U (letter i a) = bareGluino (0,i,a) := rfl

def rooted (i j α : Fin 4) (s t : Bool) : Bare :=
  ∑ a, faceScalar i j s t a * letter α a

def strength (i j α : Fin 4) : Bare :=
  ∑ a : Fin 3, (⟨fun U => algebraMap ℂ Gluinos (clover U i j a),
    clover_poly i j a⟩ : Bare) * letter α a

theorem read_rooted (U : Links) (i j α : Fin 4) (s t : Bool) :
    evaluate U (rooted i j α s t) =
      ∑ a, signal a (face U i j s t) • bareGluino (0,α,a) := by
  simp only [rooted,map_sum,map_mul,read_letter,Algebra.smul_def]
  rfl

theorem read_strength (U : Links) (i j α : Fin 4) :
    evaluate U (strength i j α) = ∑ a, clover U i j a • bareGluino (0,α,a) := by
  simp only [strength,map_sum,map_mul,read_letter,Algebra.smul_def]
  rfl

theorem ext_read {x y : Bare} (h : ∀ U, evaluate U x = evaluate U y) :
    x = y := Subtype.ext (funext h)

theorem strength_swap (i j α : Fin 4) :
    strength j i α = -strength i j α := by
  apply ext_read
  intro U
  simp only [map_neg,read_strength,clover_swap U i j,neg_smul,Finset.sum_neg_distrib]

theorem strength_average (i j α : Fin 4) :
    strength i j α =
      ∑ s, ∑ t, (sign s * sign t / 4) • rooted i j α s t := by
  apply ext_read
  intro U
  simp only [map_sum,map_smul,read_strength,read_rooted,Finset.smul_sum,smul_smul]
  simp only [Fintype.sum_bool,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [clover,sign,Bool.false_eq_true,↓reduceIte]
  module

def psi (i : Fin 4) (a : Fin 3) := bareGluino (0,i,a)

def wedge (b : Bool) (a : Fin 3) : Gluinos :=
  if b then psi 0 a * psi 1 a else psi 2 a * psi 3 a

theorem read_wedge (b : Bool) (U : Links) :
    evaluate U (spinPair (chirality b)) = ∑ a, wedge b a := by
  simp only [spinPair,map_sum,map_mul,read_letter]
  cases b <;> rfl

def bilinear (b : Bool) : Bare :=
  (if b then 2 else -2 : ℂ) • spinPair (chirality b) - 6 • 1

theorem read_bilinear (U : Links) (b : Bool) :
    evaluate U (bilinear b) = (if b then 2 else -2 : ℂ) •
      (∑ a, wedge b a) - 6 • (1 : Gluinos) := by
  simp only [bilinear,map_sub,map_smul,read_wedge,map_nsmul,map_one]

def centered : Field → Bare
  | .bilinear b => bilinear b
  | .strength i j α => strength i j α

def reference : (Field → ℂ) →ₗ[ℂ] Bare := Fintype.linearCombination ℂ centered

theorem reference_apply (u : Field → ℂ) : reference u = ∑ l, u l • centered l := by
  rw [reference,Fintype.linearCombination_apply]

theorem reference_single (l : Field) : reference (Pi.single l 1) = centered l := by
  rw [reference_apply,Fintype.sum_eq_single l (fun j hj => by simp [hj]),
    Pi.single_eq_same,one_smul]

def exchange : Equiv.Perm Field where
  toFun
    | .bilinear b => .bilinear b
    | .strength i j α => .strength j i α
  invFun
    | .bilinear b => .bilinear b
    | .strength i j α => .strength j i α
  left_inv l := by cases l <;> rfl
  right_inv l := by cases l <;> rfl

theorem neg_fixed {V : Type} [AddCommGroup V] [Module ℂ V] {x : V} (h : -x = x) :
    x = 0 := by
  apply (smul_eq_zero.mp (show (2 : ℂ) • x = 0 from ?_)).resolve_left (by norm_num)
  rw [two_smul]
  exact neg_eq_iff_add_eq_zero.mp h

theorem cancel_total {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    (σ : Equiv.Perm ι) (f : ι → V) (e : ∀ l, f (σ l) = -f l) :
    ∑ l, f l = 0 := by
  have d := Equiv.sum_comp σ f
  simp only [e,Finset.sum_neg_distrib] at d
  exact neg_fixed d

theorem cancel {u : Field → ℂ} (h : symmetric u) :
    reference u = 0 := by
  let f (l : Field) := u l • centered l
  have e (l : Field) : f (exchange l) = -f l := by
    cases l with
    | bilinear b =>
      change u (.bilinear b) • _ = -(u (.bilinear b) • _)
      simp only [h.1 b,zero_smul,neg_zero]
    | strength i j α =>
      change u (.strength j i α) • strength j i α =
        -(u (.strength i j α) • strength i j α)
      rw [h.2 j i α,strength_swap i j,smul_neg]
  rw [reference_apply]
  exact cancel_total exchange f e

theorem via_basis (u : Field → ℂ) :
    reference u = ∑ l : Index, reduce u l • centered l.val := by
  have e := cancel (remainder u)
  rw [map_sub,sub_eq_zero] at e
  rw [e,expand]
  simp only [map_sum,map_smul,unit,reference_single]

abbrev Modes := Point × Fin 4 × Fin 3 →₀ ℂ

def augment : Gluinos →ₐ[ℂ] ℂ :=
  ExteriorAlgebra.lift ℂ ⟨(0 : Modes →ₗ[ℂ] ℂ),by simp⟩

def cut (i : Fin 4) (a : Fin 3) : Gluinos →ₗ[ℂ] Gluinos :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ Modes)) (Finsupp.lapply (0,i,a))

theorem cut_one (i : Fin 4) (a : Fin 3) : cut i a 1 = 0 :=
  CliffordAlgebra.contractLeft_one _ _

theorem augment_psi (i : Fin 4) (a : Fin 3) : augment (psi i a) = 0 := by
  rw [augment,psi,bareGluino,ExteriorAlgebra.lift_ι_apply]
  rfl

theorem cut_psi (i j : Fin 4) (a b : Fin 3) :
    cut i a (psi j b) = if j = i ∧ b = a then 1 else 0 := by
  rw [cut,psi,bareGluino,ExteriorAlgebra.ι,CliffordAlgebra.contractLeft_ι]
  simp [Finsupp.single_apply,apply_ite]

theorem cut_product (i j : Fin 4) (a b : Fin 3) (v : Gluinos) :
    cut i a (psi j b * v) =
      (if j = i ∧ b = a then v else 0) - psi j b * cut i a v := by
  rw [cut,psi,bareGluino,ExteriorAlgebra.ι,CliffordAlgebra.contractLeft_ι_mul]
  simp [Finsupp.single_apply,ite_smul]

def first (i : Fin 4) (a : Fin 3) : Gluinos →ₗ[ℂ] ℂ :=
  augment.toLinearMap.comp (cut i a)

def second (i j : Fin 4) : Gluinos →ₗ[ℂ] ℂ :=
  (first j 0).comp (cut i 0)

theorem first_psi (i j : Fin 4) (a b : Fin 3) :
    first i a (psi j b) = if j = i ∧ b = a then 1 else 0 := by
  simp [first,cut_psi,apply_ite]

theorem first_product (i j k : Fin 4) (a b : Fin 3) :
    first i a (psi j b * psi k b) = 0 := by
  simp [first,cut_product,apply_ite,augment_psi]

theorem first_one (i : Fin 4) (a : Fin 3) : first i a 1 = 0 := by
  simp [first,cut_one]

theorem second_psi (i j k : Fin 4) (a : Fin 3) : second i j (psi k a) = 0 := by
  simp [second,cut_psi,apply_ite,first_one]

theorem second_one (i j : Fin 4) : second i j 1 = 0 := by
  simp [second,cut_one]

theorem second_product (i j k l : Fin 4) (a : Fin 3) :
    second i j (psi k a * psi l a) =
      (if k = i ∧ a = 0 then (if l = j ∧ a = 0 then 1 else 0) else 0) -
      (if l = i ∧ a = 0 then (if k = j ∧ a = 0 then 1 else 0) else 0) := by
  rw [second,LinearMap.comp_apply,cut_product,cut_psi]
  simp only [map_sub,mul_ite,mul_one,mul_zero]
  congr 1 <;> split <;> simp only [map_zero,first_psi]

theorem first_bilinear (i : Fin 4) (a : Fin 3) (b : Bool) (U : Links) :
    first i a (evaluate U (bilinear b)) = 0 := by
  rw [read_bilinear]
  cases b <;> simp only [map_sub,map_smul,map_nsmul,first_one,map_sum,wedge,
    Bool.false_eq_true,↓reduceIte,first_product,Finset.sum_const_zero,smul_zero,
    sub_zero]

theorem as_psi (i : Fin 4) (a : Fin 3) : bareGluino (0,i,a) = psi i a := rfl

theorem first_strength (i j k : Fin 4) (a : Fin 3) (U : Links) :
    first k a (evaluate U (strength i j k)) = clover U i j a := by
  simp only [read_strength,map_sum,map_smul,smul_eq_mul,as_psi,first_psi]
  simp

theorem second_strength (i j k l r : Fin 4) (U : Links) :
    second k l (evaluate U (strength i j r)) = 0 := by
  simp only [read_strength,map_sum,map_smul,as_psi,second_psi,smul_zero,
    Finset.sum_const_zero]

def chiral (b : Bool) : Gluinos →ₗ[ℂ] ℂ :=
  if b then second 0 1 else second 2 3

theorem chiral_bilinear (b d : Bool) (U : Links) :
    chiral b (evaluate U (bilinear d)) =
      if d = b then (if b then 2 else -2 : ℂ) else 0 := by
  rw [read_bilinear]
  cases d <;> cases b <;>
    simp only [chiral,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
      map_sub,map_smul,map_nsmul,second_one,map_sum,wedge,second_product]
  all_goals simp +decide

theorem test_strength (U : Links) (i j k r : Fin 4) (a : Fin 3) :
    first r a (evaluate U (strength i j k)) =
    if k = r then clover U i j a else 0 := by
  by_cases e : k = r
  · subst k
    simp [first_strength]
  · simp only [read_strength,map_sum,map_smul,as_psi,first_psi]
    simp [e]

end
end TargetBareClover
#print axioms TargetLabelMotion.count
#print axioms TargetBareClover.via_basis
#print axioms TargetBareClover.test_strength
#print axioms TargetBareClover.chiral_bilinear
