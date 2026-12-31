import TargetReconstruction.Cutoff.Laws
import TargetReconstruction.Cutoff.Nodes
import TargetReconstruction.Periodic.PointSupport

/-! # Translation by arbitrary vectors and the seven first laws from cutoffs -/

namespace TargetReconstruction
open Filter Paper
open scoped Topology SchwartzMap
noncomputable section
namespace CutoffProof
open Periodic

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : ℝ}
  {F : Cutoffs V} {S : Word V → ℂ} {k : ℕ}

lemma grid_value (c : CutoffLaws o d F S) (n : ℕ) (m : Fin 4 → ℤ)
    (v : Fin k → V) (f g : Fin k → Test)
    (hg : ∀ j, ∀ x : Space, g j (x + F.a n • (WithLp.toLp 2 fun μ => (m μ : ℝ) : Space)) = f j x) :
    F.value n (List.ofFn fun j => (v j, g j)) = F.value n (List.ofFn fun j => (v j, f j)) := by
  obtain ⟨τ, hE, hτ⟩ := c.grid n m
  symm
  unfold Cutoffs.value
  rw [← hE, map_list_prod, List.map_map, List.map_ofFn, List.map_ofFn]
  exact congrArg (fun p : Fin k → F.A n => F.E n (List.ofFn p).prod)
    (funext fun j => hτ _ _ _ (hg j))

lemma translation_ofFn (words : WordsNode) (near : NearNode) (c : CutoffLaws o d F S)
    (b : Space) (v : Fin k → V) (f f' : Fin k → Test)
    (hs : Separate d (List.ofFn fun j => (v j, f j)))
    (hf : ∀ j, ∀ x : Space, f' j (x + b) = f j x) :
    S (List.ofFn fun j => (v j, f' j)) = S (List.ofFn fun j => (v j, f j)) := by
  obtain ⟨m, g, K, hc, hg, hgK, hfK, ht, hK⟩ :=
    near V d F.a c.positive c.spacing b k v f f' hs hf
  have err := words V F c.continuous k v K hc
    (fun h hh => ⟨_, c.limit _ (hK h hh)⟩) g f' hgK hfK ht
  symm
  refine sub_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq
    ((c.limit _ hs).sub (c.limit _ (hK f' hfK))) err (.of_forall fun n => ?_))
  exact congrArg (fun z => z - _) (grid_value c n (m n) v f (g n) (hg n)).symm

lemma translation (words : WordsNode) (near : NearNode) (c : CutoffLaws o d F S)
    (b : Space) (w w' : Word V) (hs : Separate d w) (ht : List.Forall₂ (ShiftOf b) w w') :
    S w' = S w := by
  rw [Point.eq_move ht, Point.move]
  rw [← List.ofFn_get w] at hs ⊢
  rw [List.map_ofFn]
  exact translation_ofFn words near c b (fun j => (w.get j).1) (fun j => (w.get j).2)
    (fun j => shift b (w.get j).2) hs (fun j x => by simp [shift_apply])

end CutoffProof

theorem firstFromCutoff_of (w : WordsNode) (n : NearNode) : FirstFromCutoff := by
  intro V _ _ o d F S c
  exact CutoffProof.first c (CutoffProof.translation w n c)

end
end TargetReconstruction
