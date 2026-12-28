import XuGap.MovingWilson
import XuGap.SourceDerivative

/-!
# Path regularity of the literal ordered source coefficients

The hypotheses are entrywise and apply also to rectangular source
matrices, including zero rows and zero row count.
-/

noncomputable section
open Matrix Equiv
namespace XuGap
variable {X I K P : Type*} [TopologicalSpace X] {p : ℝ × X}
    [Fintype I] [DecidableEq I] [Fintype K]
    [Fintype P] {N k : ℕ}
    {A : ℝ × X → CBlock I} {B : ℝ × X → Matrix K I ℂ}

theorem pathC1_sourceTop (e : (K ⊕ Paired P) ≃ I)
    (ha : ∀ i j, PathC1 (fun z => A z i j) p)
    (hb : ∀ i j, PathC1 (fun z => B z i j) p) :
    PathC1 (fun z => sourceTop e (A z) (B z)) p := by
  simp only [sourceTop,berezinTop,sourceWord,linearWord,pairingWord,div_eq_mul_inv]
  refine PathC1.mul (pathC1_sum _ (fun σ _ => ?_)) (pathC1_const _)
  exact (pathC1_const _).mul ((pathC1_prod _ (fun i _ => hb i _)).mul
    (pathC1_prod _ (fun _ _ => ha _ _)))

theorem pathC1_slotWord (o : I ≃ Fin N) (hn : 0 < N) {R : ℝ × X → Matrix (Fin k) I ℂ}
    (ha : ∀ i j, PathC1 (fun z => A z i j) p)
    (hb : ∀ i j, PathC1 (fun z => R z i j) p) :
    PathC1 (fun z => slotWord o (A z) (R z)) p := by
  by_cases he : k ≤ N ∧ (N-k)%2 = 0
  · have hr : k + ((N-k)/2)*2 = N := by omega
    simp_rw [slotWord_top o hn _ _ hr]
    exact pathC1_sourceTop _ ha hb
  simp only [slotWord_missing o hn _ _ he]
  exact pathC1_const _

end XuGap

#print axioms XuGap.pathC1_sourceTop
#print axioms XuGap.pathC1_slotWord
