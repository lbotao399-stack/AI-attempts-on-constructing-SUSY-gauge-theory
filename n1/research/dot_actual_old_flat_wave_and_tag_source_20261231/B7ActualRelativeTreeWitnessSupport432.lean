import OriginalActualCommonTreeGauge851
import OriginalActualCenteredCellLabelCount851
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
Exact actual relative-tree support on the original CommonForest.
Use the complete selected POTENTIAL changed-link set; do not remove
a site simply because the relative group equals 1 at one evaluation.
Source-only support algebra, not a compiler replay or all-owner proof.
-/
noncomputable section
namespace XuGap.B7ActualRelativeTreeWitnessSupport432
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativeSignedPathStokes948 ActualCommonTreeGauge851
open scoped BigOperators

variable {n : ℕ} [NeZero n]

/-- Same positive stored physical link as signedTransport; a reverse
step reads its actual predecessor. -/
def relativeRouteRead (x : Site n) : Step → Link n
  | .inl j => (x,j)
  | .inr j => (retreat x j,j)

def relativeRouteReads (x : Site n) : List Step → List (Link n)
  | [] => []
  | s :: tail => relativeRouteRead x s ::
      relativeRouteReads (stepEnd x s) tail

theorem relativeTransport_eq_of_reads (U V : Config n) (x : Site n)
    (p : List Step)
    (h : ∀ e ∈ relativeRouteReads x p, U e = V e) :
    signedTransport U x p = signedTransport V x p := by
  induction p generalizing x with
  | nil => rfl
  | cons s tail ih =>
      have hfirst : U (relativeRouteRead x s) =
          V (relativeRouteRead x s) := by
        exact h _ (by simp [relativeRouteReads])
      have htail : ∀ e ∈ relativeRouteReads (stepEnd x s) tail,
          U e = V e := by
        intro e he
        exact h e (by simp [relativeRouteReads, he])
      have hrt := ih (stepEnd x s) htail
      have hu : stepUnit U x s = stepUnit V x s := by
        cases s with
        | inl i => simpa [relativeRouteRead,stepUnit] using hfirst
        | inr i =>
            simpa [relativeRouteRead,stepUnit] using
              congrArg (fun g : SU2 => g⁻¹) hfirst
      simp only [signedTransport,hu,hrt]

/-- The real actual root frame is unchanged whenever its ENTIRE
fixed physical route reads agree, not merely the outer site value. -/
theorem relTree_eq_one_of_reads (U V : Config n) (F : CommonForest n)
    (x : Site n)
    (h : ∀ e ∈ relativeRouteReads (F.root x) (F.route x), U e = V e) :
    relTree U V F x = 1 := by
  have hrt := relativeTransport_eq_of_reads U V (F.root x) (F.route x) h
  simp [relTree,undoTree,hrt]

theorem relTree_ne_one_has_actual_read
    (U V : Config n) (F : CommonForest n) (x : Site n)
    (h : relTree U V F x ≠ 1) :
    ∃ e ∈ relativeRouteReads (F.root x) (F.route x), U e ≠ V e := by
  classical
  by_contra hn
  apply h
  apply relTree_eq_one_of_reads
  intro e he
  by_contra hne
  exact hn ⟨e,he,hne⟩

/-- One actual physical link's tree-read fiber. Its physical size
is bounded by the genuine chosen internal cell tree, not by the
definition CommonForest alone. -/
def relativeReadFiber (F : CommonForest n) (e : Link n) :
    Finset (Site n) := by
  classical
  exact Finset.univ.filter (fun x =>
    e ∈ relativeRouteReads (F.root x) (F.route x))

/-- S is the actual designated possible changed-link roster, not the
set of nonzero differences at the evaluation point. -/
def relativePotentialSites (F : CommonForest n) (S : Finset (Link n)) :
    Finset (Site n) := by
  classical
  exact S.biUnion (relativeReadFiber F)

theorem mem_relativePotentialSites
    (F : CommonForest n) (S : Finset (Link n)) (x : Site n) :
    x ∈ relativePotentialSites F S ↔
      ∃ e ∈ S, e ∈ relativeRouteReads (F.root x) (F.route x) := by
  classical
  simp [relativePotentialSites,relativeReadFiber]

theorem relTree_ne_one_mem_potential
    (U V : Config n) (F : CommonForest n) (S : Finset (Link n))
    (hS : ∀ e, U e ≠ V e → e ∈ S) (x : Site n)
    (h : relTree U V F x ≠ 1) :
    x ∈ relativePotentialSites F S := by
  obtain ⟨e,he,hne⟩ := relTree_ne_one_has_actual_read U V F x h
  exact (mem_relativePotentialSites F S x).2 ⟨e,hS e hne,he⟩

/-- If the actual block-tree geometry has fiber bound B (L^4 for
an internal tree in a disjoint L^4-cell), no arbitrary site entropy
appears. This lemma deliberately does not infer B from CommonForest.
-/
theorem relativePotentialSites_card
    (F : CommonForest n) (S : Finset (Link n)) (B : ℕ)
    (hB : ∀ e ∈ S, (relativeReadFiber F e).card ≤ B) :
    (relativePotentialSites F S).card ≤ S.card * B := by
  classical
  calc
    _ ≤ ∑ e ∈ S, (relativeReadFiber F e).card := by
      simpa [relativePotentialSites] using (Finset.card_biUnion_le :
        (S.biUnion (relativeReadFiber F)).card ≤
          ∑ e ∈ S, (relativeReadFiber F e).card)
    _ ≤ ∑ _e ∈ S, B := by
      exact Finset.sum_le_sum hB
    _ = _ := by simp

section CenteredPhysicalCell
open ActualGeneratedSeedGeometry851 ActualCenteredCellLabelCount851
variable {m : ℕ} [NeZero m]

/-- A true internal-tree read belongs to its actual centered physical
cell. Reuse the compiled original centered-digit injection, not a
postulated independent vertex count. The actual internal-route
hypothesis must be supplied by the chosen tree registration. -/
theorem relativeReadFiber_centeredCard
    (L : ℕ) (hL : 0 < L) (hn : n = L*m)
    (F : CommonForest n)
    (hInternal : ∀ x e,
      e ∈ relativeRouteReads (F.root x) (F.route x) →
      nativeCenteredParent (m:=m) L e.1 = nativeCenteredParent (m:=m) L x)
    (e : Link n) :
    (relativeReadFiber F e).card ≤ L^4 := by
  classical
  let A := relativeReadFiber F e
  let f : Site n → (Fin 4 → Fin L) := nativeChildOffset L hL
  have hpar : ∀ x ∈ A,
      nativeCenteredParent (m:=m) L x = nativeCenteredParent (m:=m) L e.1 := by
    intro x hx
    have hx' : e ∈ relativeRouteReads (F.root x) (F.route x) := by
      simpa [A,relativeReadFiber] using hx
    exact (hInternal x e hx').symm
  have hinj : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y := by
    intro x hx y hy he
    apply nativeCenteredDigitInjective L hL hn
    apply Prod.ext
    · exact (hpar x hx).trans (hpar y hy).symm
    · exact he
  have hh : (A.image f).card = A.card :=
    Finset.card_image_of_injOn (fun x hx y hy he => hinj x hx y hy he)
  change A.card ≤ L^4
  rw [←hh]
  calc
    _ ≤ Fintype.card (Fin 4 → Fin L) := Finset.card_le_univ _
    _ = _ := by simp [Fintype.card_pi]

theorem relativePotentialSites_centeredCard
    (L : ℕ) (hL : 0 < L) (hn : n = L*m)
    (F : CommonForest n)
    (hInternal : ∀ x e,
      e ∈ relativeRouteReads (F.root x) (F.route x) →
      nativeCenteredParent (m:=m) L e.1 = nativeCenteredParent (m:=m) L x)
    (S : Finset (Link n)) :
    (relativePotentialSites F S).card ≤ S.card * L^4 :=
  relativePotentialSites_card F S (L^4)
    (fun e _ => relativeReadFiber_centeredCard L hL hn F hInternal e)

end CenteredPhysicalCell

end XuGap.B7ActualRelativeTreeWitnessSupport432
#print axioms XuGap.B7ActualRelativeTreeWitnessSupport432.relTree_ne_one_has_actual_read
#print axioms XuGap.B7ActualRelativeTreeWitnessSupport432.relTree_ne_one_mem_potential
#print axioms XuGap.B7ActualRelativeTreeWitnessSupport432.relativePotentialSites_card

#print axioms XuGap.B7ActualRelativeTreeWitnessSupport432.relativePotentialSites_centeredCard
