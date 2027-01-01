import Recon.Proof.StripTurned

/-!
# Recovering the interior value for turned labels

The finite expansion is the one in Recon.StripT.vector. Two applications
of uniqueness on the lower edge identify the value on the diagonal.
This keeps the continuation of the final labels, which may be a
different choice from those of the basis words.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix Set GoT GoT.Theory LatticeGap Recon
open Recon.Fixed hiding op

namespace SectorGap.Turn

variable {T : Theory} {n : ℕ}

def Regular (G : ℂ → ℂ) : Prop :=
  ContinuousOn G cl ∧ DifferentiableOn ℂ G Fixed.op

theorem Regular.same (sf : StripFacts) {F G : ℂ → ℂ} (a : Regular F) (b : Regular G)
    (e : ∀ s : ℝ, F s = G s) {t : ℂ} (ht : t ∈ cl) : F t = G t :=
  sub_eq_zero.mp (sf.1 (fun z => F z - G z) (a.1.sub b.1) (a.2.sub b.2)
    (fun s => sub_eq_zero.mpr (e s)) _ ht)

def turn (t : ℂ) (V : Fin n → T.L) : Fin n → T.L :=
  fun j => T.rot (bz t, bz t) (V j)

theorem undo (t : ℂ) (V : Fin n → T.L) : turn (T := T) t (turn (T := T) (-t) V) = V := by
  funext j
  simp only [turn,rot_rot,add_neg_cancel,bz_zero,show ((1,1) : SL2 × SL2) = 1 from rfl,map_one,Module.End.one_apply]

theorem diagonal (sf : StripFacts) (hL : LabelSpaces T) (hR : LabelRotations T)
    (U : Fin n → T.L) (q : (Fin n → T.L) → ℂ → ℂ) (reg : ∀ V, Regular (q V))
    (K : ℝ → MultilinearMap ℂ (fun _ : Fin n => T.L) ℂ)
    (edge_eq : ∀ V, ∀ s : ℝ, q V s = K s V)
    {c : ℂ} (e : ∀ s : ℝ, K s (turn (T := T) s U) = c)
    {t : ℂ} (ht : t ∈ cl) :
    q (turn (T := T) t U) t = c := by
  classical
  choose d b p hp a using fun j => StripT.label hL hR (U j)
  let F (z y : ℂ) := ∑ k : ∀ j, Fin (d j), (∏ j, p j (k j) z) * q (fun j => b j (k j)) y
  have formula (z : ℂ) (s : ℝ) : F z s = K s (turn (T := T) z U) := by
    unfold turn
    simp only [F,edge_eq,a]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MultilinearMap.map_smul_univ,smul_eq_mul]
  have good (u : ℂ → ℂ) (hu : Differentiable ℂ u) : Regular fun y => F (u y) y := by
    constructor
    · refine continuousOn_finset_sum _ fun k _ => ?_
      exact (continuous_finset_prod _ fun j _ => ((hp j (k j)).comp hu).continuous).continuousOn.mul
        (reg _).1
    · exact DifferentiableOn.sum fun k _ =>
        (Differentiable.finset_prod fun j _ => (hp j (k j)).comp hu).differentiableOn.mul (reg _).2
  calc
    _ = F t t := Regular.same sf (reg _) (good (fun _ => t) (differentiable_const _))
      (fun s => (edge_eq _ s).trans (formula t s).symm) ht
    _ = c := Regular.same sf (good id differentiable_id)
      (G := fun _ => c) ⟨continuousOn_const,differentiableOn_const _⟩
      (fun s => (formula s s).trans (e s)) ht

end SectorGap.Turn

#print axioms SectorGap.Turn.Regular.same
#print axioms SectorGap.Turn.undo
#print axioms SectorGap.Turn.diagonal
