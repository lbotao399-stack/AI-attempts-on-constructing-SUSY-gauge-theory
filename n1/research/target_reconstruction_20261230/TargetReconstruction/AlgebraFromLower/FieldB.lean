import TargetReconstruction.AlgebraFromLower.Nodes
import TargetReconstruction.Words.Assemble

/-! Integrate the first point of a word separately. -/
namespace TargetReconstruction.LowerAlgebra.A_Field
open MeasureTheory Paper Words
noncomputable section

variable {V : Type} {k : ℕ} {v : Fin k → V} {f : Fin k → Test}

theorem cons_word (a : V) (g : Test) (v : Fin k → V) (f : Fin k → Test) :
    word (Fin.cons a v) (Fin.cons g f) = (a,g) :: word v f := by
  simp only [word, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

theorem change_labels (h : Disjoined (word v f)) (u : Fin k → V) :
    Disjoined (word u f) := by
  refine ⟨?_, List.pairwise_ofFn.mpr fun {_ _} hij => List.pairwise_ofFn.mp h.2 hij⟩
  intro e he
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
  exact Assembly.compact h j

variable [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ} {G : Points V}

def product (f : Fin k → Test) (x : Fin k → Space) : ℂ := ∏ j, f j (x j)

theorem integrable_word (E : Smooth W G) (h : Disjoined (word v f)) :
    Integrable (fun x => product f x * G k x v) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := Assembly.box f) ?_).mp
  · have cp : Continuous (product f) := continuous_finsetProd _ fun j _ =>
      (f j).continuous.comp (continuous_apply j)
    exact (cp.continuousOn.mul ((E.smooth k v).continuousOn.mono
      (fun _ hx => Assembly.injective h hx))).integrableOn_compact (Assembly.compact_box h)
  · exact fun _ hx => Assembly.mem_box (left_ne_zero_of_mul hx)

theorem value_word (E : Smooth W G) (h : Disjoined (word v f)) :
    W (word v f) = ∫ x, product f x * G k x v :=
  (E.value _ h).trans (Periodic.Point.value_fn G (fun i => (v i, f i)))

def insert (G : Points V) (a : V) (g : Test) (v : Fin k → V) (f : Fin k → Test)
    (x : Fin k → Space) : ℂ :=
  product f x * ∫ p, g p * G (k+1) (Fin.cons p x) (Fin.cons a v)

theorem value_cons (E : Smooth W G) {a : V} {g : Test}
    (h : Disjoined ((a,g) :: word v f)) :
    Integrable (insert G a g v f) ∧ W ((a,g) :: word v f) = ∫ x, insert G a g v f x := by
  rw [← cons_word] at h ⊢
  let F := fun x => product (Fin.cons g f) x * G (k+1) x (Fin.cons a v)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Space) 0).symm
  have mp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => Space) 0).symm
  have hi : Integrable (F ∘ e) (volume.prod volume) :=
    mp.integrable_comp_of_integrable (integrable_word E h)
  have eq : insert G a g v f = fun x => ∫ p, (F ∘ e) (p,x) := by
    funext x
    rw [insert, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    change _ = F ((0 : Fin (k+1)).insertNth p x)
    rw [Fin.insertNth_zero']
    simp only [F, product, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  rw [eq, value_word E h]
  exact ⟨hi.integral_prod_right, (mp.integral_comp' F).symm.trans (integral_prod_symm _ hi)⟩

end
end TargetReconstruction.LowerAlgebra.A_Field
