import Recon.Proof.SmoothTools

/-!
# `OrderedKernel` from its nodes
-/

noncomputable section
open scoped ContDiff SchwartzMap Topology ComplexConjugate
open MeasureTheory Filter Function Metric GoT LatticeGap LatticeDag LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel

namespace Recon.Smooth

/-- **The composition.** -/
theorem orderedKernel_of {P : Programme} (dirs : Directions) (ext : Extend) (dec : CutDecay) (ker : KernelOfDecay) (glue : GlueLater)
    (mul : LimitMulti P.R) (bdd : LimitBdd P.R) (turn : TurnCut P.R) : OrderedKernel P := by
  intro s k
  refine glue k (s.S k) (mul s k) fun V y hy => ?_
  obtain ⟨r₁, hr₁, ord⟩ := exists_apart hy
  obtain ⟨r₂, hr₂, m, C, hC⟩ := bdd s k V y hy
  obtain ⟨ε, hε, ht⟩ := turn s k y hy
  obtain ⟨n, ind, hn⟩ := dirs ε hε
  choose r₃ hr₃ m₃ h₃ using fun a : Fin 4 => ht (n a) (hn a).1 (hn a).2 V
  obtain ⟨r₄, hr₄, h₄⟩ := exists_small (fun p : Fin 4 × Fin k => r₃ p.1 p.2) fun p => hr₃ p.1 p.2
  set R := min r₁ r₂
  have hR : 0 < R := lt_min hr₁ hr₂
  obtain ⟨W, m', hW, e⟩ := ext k (s.S k V) y R C m hR (fun f hf => hC f (hf.mono (min_le_right _ _)))
    (fun f a x x' h h' => (mul s k).addR V f a x x' (In.ordered ord (h.mono (min_le_left _ _))) (In.ordered ord (h'.mono (min_le_left _ _))))
    (fun f a c x h => (mul s k).smulR V f a c x (In.ordered ord (h.mono (min_le_left _ _))))
  set M := max m' (Finset.univ.sup fun p : Fin 4 × Fin k => m₃ p.1 p.2)
  set r := min r₄ (R / 4)
  have hr : 0 < r := lt_min hr₄ (by linarith)
  have hrR : r < R / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hW' : BddBy W M := by
    obtain ⟨C, hC⟩ := hW
    exact ⟨|C|, fun f => (hC f).trans (mul_le_mul (le_abs_self C) (Finset.prod_le_prod (fun i _ => sn_nonneg _ _) fun i _ => sn_mono (le_max_left _ _) _)
      (Finset.prod_nonneg fun i _ => sn_nonneg _ _) (abs_nonneg C))⟩
  have cb : ∀ j a, CutBdd y r M W j (n a) := fun j a =>
    ((h₃ a j).mono ((min_le_left _ _).trans (h₄ (a, j)))
      ((Finset.le_sup (f := fun p : Fin 4 × Fin k => m₃ p.1 p.2) (Finset.mem_univ (a, j))).trans (le_max_right _ _))).congr hrR e
  obtain ⟨χ, c1, c2, c3⟩ := exists_window y (half_pos hr) (half_lt_self hr)
  obtain ⟨g, hg, h⟩ := ker k W M hW' y (r / 2) χ c1 c3 (dec k W M hW' y r n ind cb χ c1 c2)
  exact ⟨r / 2, half_pos hr, g, hg, fun f hf => by rw [← e f (hf.mono (by linarith)), h f hf]⟩

/-- **The leaf** from the nodes and from facts that the root theorem has at its place: the bounds, the invariance under translations and under rotations. -/
theorem orderedKernel_of_nodes {P : Programme} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} {o : Selection P.R → Ops}
    (hA : Leaves P.R z D) (hS : SeamTranslation D) (hT : LatticeTranslation P.R) (rot : WordRotation P o)
    (dirs : Directions) (ext : Extend) (dec : CutDecay) (ker : KernelOfDecay) (glue : GlueLater)
    (mul : LimitMulti P.R) (bdd : Leaves P.R z D → LimitBdd P.R) (far : Leaves P.R z D → SeamTranslation D → LatticeTranslation P.R → LimitMulti P.R → FarBdd P.R)
    (time : Leaves P.R z D → LatticeTranslation P.R → LimitMulti P.R → LimitBdd P.R → FarBdd P.R → TimeCut P.R)
    (turn : WordRotation P o → LimitMulti P.R → TimeCut P.R → TurnCut P.R) : OrderedKernel P :=
  orderedKernel_of dirs ext dec ker glue mul (bdd hA) (turn rot mul (time hA hT mul (bdd hA) (far hA hS hT mul)))

end Recon.Smooth
