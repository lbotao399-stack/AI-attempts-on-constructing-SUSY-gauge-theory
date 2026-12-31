import ChargeLimit.FreeGramAdj
import ChargeLimit.ReflectionForm

/-! Literal one-letter instances of the article's reflection recursion. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

open Ordered Reflection

def labels (a b : Cube.Input) : Fin 2 → Paper.Field := ![label a,label b]

def slots (g : Test) : Fin 2 → Test := twoSlots (reflect g) g

def observed (D : Data) (g : Test) : Table := Matrix.of fun a b =>
  D.get (labels a b) (packetTest (slots g))

lemma word_pair (D : Data) (g : Test) (a b : Cube.Input) :
    euclideanWord D [(label a,reflect g),(label b,g)] =
      observed D g a b / (clock a.1 * clock b.1) := by
  have hl : (fun i : Fin 2 => ([(label a,reflect g),(label b,g)].get i).1) = labels a b := by
    funext i
    fin_cases i <;> rfl
  have ht : (fun i : Fin 2 => ([(label a,reflect g),(label b,g)].get i).2) = slots g := by
    funext i
    fin_cases i <;> rfl
  erw [euclideanWord,hl,ht,observed,Matrix.of_apply,factor,Fin.prod_univ_two]
  rfl

lemma conjugation_sum (a : Cube.Input) (f : Paper.Field → ℂ) :
    ∑ l, conjugation (label a) l * f l =
      ∑ c : Fin 4, conjugation (label a) (label (a.1,c)) * f (label (a.1,c)) := by
  rw [Physical.Frames.sum_fields]
  simp only [label,conjugation,zero_mul,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single a.1.val.1]
  · rw [Finset.sum_eq_single a.1.val.2]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    simp
  · intro i _ hi
    simp [Ne.symm hi]
  simp

theorem os_entry (D : Data) (g : Test) (a b : Cube.Input) :
    osEntry D [(label a,g)] [(label b,g)] = adj (observed D g) a b := by
  rw [osEntry,conjugation_sum,adj,Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [osEntry,word_pair]

theorem os_test (D : Data) (g : Test) (v : Spin) :
    Reflection.form Finset.univ (fun a => [(label a,g)]) (vector v) (osEntry D) =
      test (observed D g) v v := by
  rw [← adj_form,form_eq]
  simp only [Reflection.form,os_entry,Complex.star_def]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end ChargeLimit.FreeGram
