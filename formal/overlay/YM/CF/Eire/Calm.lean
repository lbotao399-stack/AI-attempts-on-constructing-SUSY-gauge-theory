import YM.CF.Eire.Glory
import YM.CF.Hive.Calm
import YM.CF.Scion.Calm

/-! # Every term of the fluctuation step is neutral

`Dress.blazon` is one term of the new effective action before the integral over the fluctuations.
If the terms of the previous action and the renormalization factors are neutral, so is `blazon`. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
noncomputable section
namespace YM.CF.Eire
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open CF.Appel CF.Newt CF.Char CF.Neige CF.Summit Next Next.Fluctuations Next.SectorChange Next.SectorChange.Rows Next.SectorChange.Wisps Next.SectorChange.Schur MultiNext.SignedSource Lyre Banjo Analysis Pressure AnalyticBridge.MarginalMultiplier3b1d PatchReads SectorNext.Remainder SectorNext.Remainder.Scales Planned.AtomRegular Extra.Iteration Extra.Iteration.Scales
open Skye Scree
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Kronecker Classical Matrix.Norms.L2Operator
open AnalyticBridge.Annulus1AD Ac Esti
open Atala Forge Cloak Rill Hive Fock Stilo Palot Scion
open Cube Lat Tenant Tulip
open Pastry Hake Levier Urn Peaks Fock Laic Branch Drapes
attribute [local instance] opCStarAlgebra
open Rush Scroll Paige Vault Phase Acorn Spire
attribute [local instance] opCStarAlgebra
variable {N P B : Side} {S : StepData (Domain N B) (Domain P B)} {r D : ℕ}

/-- A bilinear with one creation and one annihilation field is neutral. -/
lemma neutral_boat {n : Type*} [LinearOrder n] [Fintype n] (A : Op n) : Neutral (Hest.boat A) := fun c => by
  rw [Hest.sailR]
  exact congrArg Hest.boat (Scion.sings_phase c A)

section block
variable {A : Side} {j k : ℕ} {o : Odd A.val} {Y : Pricing j A o (Thread j)} {e : ℝ} {q : Grasp Y B e}
  {I : Aim (mid P B)} {M : Male} {K t a d : ℝ} (V : ∀ A : Support (Domain P B), Lend P B e A) (X : Tints P B e)
  (T T' U U' : Pane (mid P B)) (G : Ids (mid P B))
lemma still_post (p : Vista q M I V k K t a d) (Z : Finset (Hos S r)) (i : Kite S r) :
    Still (postM S D V X T U G Z i) := by
  unfold postM; split
  · unfold Scion.stock
    exact Still.smul (Hive.still_hula p (dance_g S i.1) _ _ _) _
  · exact Still.zero
lemma still_paint (p : Vista q M I V k K t a d) (Z : Finset (Kite S r)) (l : List (Hos S r)) :
    Still (paint S D V X T U G Z l) := by
  induction l with
  | nil => exact Still.one
  | cons i l ih =>
    refine Still.mul ?_ ih
    unfold rankG; split
    · exact Still.sum _ fun j _ => still_post V X T U G p _ j
    · exact Still.one
end block

section source
variable {m c : Side} (S : StepData c (More m)) (x : ℝ) {R : GramM m} (V : Monk SU.group S) (U : Ids m)
  (P : Tube SU.group S) (q : Chi) (d : ℝ) (l : ℕ)
lemma neutral_OpK (v : Copies R) (F : Rust m) : Neutral (OpK S x R V U P q d l F) := by
  rcases F with i|i
  · change Neutral (sheer S x R V P q d l i)
    unfold sheer; dsimp only; split
    · refine Neutral.rsmul _ (Neutral.sub (Neutral.exp ?_) Neutral.one)
      split
      · obtain ⟨a,b,p⟩ := v.capital i.1; exact p.numberV _
      · obtain ⟨a,b,p⟩ := v.heritage i.1; exact p.numberV _
    · exact Neutral.zero
  · change Neutral (shineK S x R V U P q d l i)
    unfold shineK; dsimp only; split
    · obtain ⟨a,b,p⟩ := v.forced i; exact Neutral.rsmul _ (p.numberV _)
    · exact Neutral.zero
lemma neutral_prod {n ι : Type*} [LinearOrder n] [Fintype n] (s : Finset ι) {f : ι → ribbon n}
    (h : ∀ i∈s, Neutral (f i)) : Neutral (∏ i∈s, f i) := fun c => by
  rw [map_prod]; exact Finset.prod_congr rfl fun i hi => h i hi c
lemma neutral_lure (v : Copies R) (F : Finset (Rust m)) : Neutral (lure S x R V U P q d l F) :=
  neutral_prod _ fun i _ => neutral_OpK S x V U P q d l v i
end source

namespace Dress
variable {G : Ratio (mid N B) (mid P B)} {e_ : ℝ} {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : ι → Palot.leaf (Site (Domain N B))} {M : Monk SU.group S} {R : GramM (mid P B)}
  (U : Dress (r:=r) G S e_ D M R k X) (x : ℝ) (l : ℕ)
lemma still_song {A : Side} {j : ℕ} {o : Odd A.val} {Y : Pricing j A o (Thread j)} {e : ℝ} {q : Grasp Y B e} {I : Aim (mid P B)} {M' : Male} {K t a d : ℝ} {k' : ℕ} {X : ι → Palot.leaf (Site (Domain N B))} {D : ℕ}
    (U : Dress (r:=r) G S e D M R k X) (p : Vista q M' I U.pens k' K t a d) (i : Troupe S r ι) : Still (U.songP i) :=
  still_paint _ _ _ _ _ p _ _
theorem neutral_blazon (hs : ∀ i, Still (U.songP i)) (hr : ∀ i j, Neutral (U.rare i j)) (hc : ∀ i j, Neutral (U.coin i j))
    (i : Troupe S r ι) (H : Ride S) : Neutral (U.blazon x l i H) := by
  unfold blazon; split
  · refine neutral_vigor _ (fun T => ?_) H
    unfold Scion.tempo; split
    · refine Rests.mul ?_ (neutral_iff.mp ?_)
      · refine rests_issue _ _ _ _ ?_ (neutral_iff.mp ?_) (hs i)
        · have h : Flour univ (U.bodyL x l i).val := by
            unfold bodyL; apply (stretch_ok _).mp; apply Subalgebra.prod_mem; intro j _; apply (stretch_ok _).mpr
            exact (witnessH S x R _ U.cloth U.pipe _ _ _ U.copies j).lift (subset_univ _)
          rw [h.pin]; exact snack fun i _ => spanS (spanPt _) _
        · exact neutral_lure S x _ _ _ _ _ _ U.copies _
      · exact Neutral.mul (neutral_prod _ fun j _ => hr _ j) (neutral_prod _ fun j _ => hc _ j)
    · exact Rests.zero
  · exact Neutral.zero
end Dress
end YM.CF.Eire
end
