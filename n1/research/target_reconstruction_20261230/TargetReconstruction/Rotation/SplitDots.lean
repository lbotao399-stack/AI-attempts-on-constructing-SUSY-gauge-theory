import TargetReconstruction.Rotation.ConeKernel
import TargetReconstruction.Rotation.TailTensor

/-! Point words at distinct points, and changes of a single entry. -/

namespace TargetReconstruction.Rotation.Split
open Matrix Complex MeasureTheory Filter Paper Tail
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}


def Sep (w : Dots V) := w.Pairwise fun e f => e.2 ≠ f.2

def Past' (w : Dots V) :=
  (w.map fun e => e.2 3).Nodup ∧ ∀ e ∈ w, e.2 3 < 0

lemma Sep.inj {w : Dots V} (h : Sep w) :
    Function.Injective (fun i => (w.get i).2) := by
  have a := List.pairwise_iff_get.mp h
  intro i j e
  exact le_antisymm (le_of_not_gt fun l => a j i l e.symm) (le_of_not_gt fun l => a i j l e)

lemma Past'.sep {w : Dots V} (h : Past' w) : Sep w := by
  exact (List.pairwise_map.mp h.1).imp fun ne e => ne (congrArg (· 3) e)

lemma Past'.push {w : Dots V} (h : Past' w) {a : Space} (ha : a 3 ≤ 0) :
    Past' (pushed a w) := by
  constructor
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map, pushed, List.pairwise_map]
    exact (List.pairwise_map.mp h.1).imp fun ne e => ne (add_right_cancel e)
  · simp only [pushed, List.forall_mem_map, PiLp.add_apply]
    exact fun e he => add_neg_of_neg_of_nonpos (h.2 e he) ha

lemma separated {w v : Dots V} (h : Past' w) (g : Past' v) :
    Sep (mirrored o w ++ v) := by
  refine List.pairwise_append.mpr ⟨?_, g.sep, ?_⟩
  · rw [mirrored, List.pairwise_reverse, List.pairwise_map]
    exact h.sep.imp fun ne e =>
      ne (((show Function.Involutive flip from Cone.flip_flip).injective e).symm)
  · simp only [mirrored, List.mem_reverse, List.forall_mem_map]
    intro e he f hf eq
    have a := congrArg (fun p : Space => p 3) eq
    simp only [Cone.flip_time] at a
    linarith [h.2 e he, g.2 f hf]

lemma dots_fn {k : ℕ} (G : Points V) (f : Fin k → V × Space) :
    dots G (List.ofFn f) = G k (fun j => (f j).2) (fun j => (f j).1) := by
  unfold dots
  simp only [List.get_ofFn]
  exact (show ∀ (n : ℕ) (h : n = k), G n (fun i => (f (Fin.cast h i)).2)
    (fun i => (f (Fin.cast h i)).1) = G k (fun i => (f i).2) (fun i => (f i).1) from
    fun n h => by subst n; rfl) _ _

lemma dots_map (G : Points V) (w : Dots V) (f : V × Space → V × Space) :
    dots G (w.map f) = G w.length (fun j => (f (w.get j)).2) (fun j => (f (w.get j)).1) := by
  simpa only [← List.map_ofFn, List.ofFn_get, Function.comp_apply] using
    dots_fn G (f ∘ w.get)

lemma translate (ha : RightAngles o G) {w : Dots V} (hw : Sep w) (a : Space) :
    dots G (pushed a w) = dots G w := by
  rw [pushed, dots_map]
  exact ha.translation _ a _ _ hw.inj

def ent (w : Dots V) {m : ℕ} (h : w.length = m) (i : Fin m) :=
  w[i.val]'(by omega)

lemma dotEnt (G : Points V) (w : Dots V) {m : ℕ} (h : w.length = m) :
    dots G w = G m (fun i => (ent w h i).2) (fun i => (ent w h i).1) := by
  subst m; rfl

lemma injEnt {w : Dots V} (hw : Sep w) {m : ℕ} (h : w.length = m) :
    Function.Injective (fun i => (ent w h i).2) := by
  subst m; exact hw.inj

private def slot (l r : Dots V) : Fin (l.length + (r.length + 1)) := ⟨l.length, by omega⟩

private def line (l r : Dots V) (x : Space) (a : V) :=
  ent (l ++ (a,x) :: r) (m := l.length + (r.length + 1)) (by simp)

private lemma atSlot (l r : Dots V) (x : Space) (a b : V) :
    (fun i => (line l r x a i).1) =
    Function.update (fun i => (line l r x b i).1) (slot l r) a := by
  funext i
  rw [Function.update_apply]
  simp only [line, ent, Fin.ext_iff, slot]
  split
  next h => simp [h]
  next h =>
    by_cases hi : i.val < l.length
    · simp [List.getElem_append_left hi]
    · simp [List.getElem_append_right (le_of_not_gt hi), List.getElem_cons,
        show i.val - l.length ≠ 0 by omega]

private lemma atPos (l r : Dots V) (x : Space) (a b : V) :
    (fun i => (line l r x a i).2) = (fun i => (line l r x b i).2) := by
  funext i
  simp only [line, ent]
  by_cases hi : i.val < l.length
  · simp [List.getElem_append_left hi]
  · simp [List.getElem_append_right (le_of_not_gt hi), List.getElem_cons]
    split <;> rfl

private lemma dotSlot (G : Points V) (l r : Dots V) (x : Space) (v : V) :
    dots G (l ++ (v,x) :: r) =
    G _ (fun i => (line l r x 0 i).2)
      (Function.update (fun i => (line l r x 0 i).1) (slot l r) v) := by
  rw [← atPos l r x v 0, ← atSlot l r x v 0]
  exact dotEnt _ _ _

lemma replace (l r : Dots V) (x : Space) {v u : V} (h : IsNull G (v-u))
    (hs : Sep (l ++ (v,x) :: r)) :
    dots G (l ++ (v,x) :: r) = dots G (l ++ (u,x) :: r) := by
  rw [dotSlot, dotSlot, ← sub_eq_zero, ← MultilinearMap.map_update_sub]
  apply h
  rw [atPos l r x 0 v]
  exact injEnt hs _

lemma dotAdd (G : Points V) (l r : Dots V) (x : Space) (v u : V) :
    dots G (l ++ (v+u,x) :: r) = dots G (l ++ (v,x) :: r) + dots G (l ++ (u,x) :: r) := by
  rw [dotSlot, dotSlot, dotSlot, MultilinearMap.map_update_add]

lemma dotScale (G : Points V) (l r : Dots V) (x : Space) (v : V) (c : ℂ) :
    dots G (l ++ (c • v,x) :: r) = c * dots G (l ++ (v,x) :: r) := by
  rw [dotSlot, dotSlot, MultilinearMap.map_update_smul, smul_eq_mul]


end
end TargetReconstruction.Rotation.Split
