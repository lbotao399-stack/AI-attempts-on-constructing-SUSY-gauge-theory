import OriginalActualCommonTreeGauge851
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

/-!
Actual corrected original fixed-sector numerical reference. The original
assigned repair link set is frozen BEFORE expanding optional guards.
No physical occupancy projection is asserted for the un-clipped hybrid.
The same original raw column and coarse W are retained. Strict replay
pending; original actual compulsory seed/tag admissibility remains a
separate source receipt.
-/
noncomputable section
namespace XuGap.ActualOriginalMaskFrozenCommonFineJan02
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
 ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948
 ActualRepairedGaugeFrame851 ActualRepairCompatiblePair851
 ActualRepairClippedField851 ActualRepairPathCompatibility851
 ActualReplicaPlaquette851 ActualReplicaParent851 ActualCommonTreeGauge851
open scoped BigOperators
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- Actual original sector's assigned independent fine repair links.
Outside that assignment the numerical extension uses the raw link. -/
def frozenHybrid (assigned : Finset (Link n)) (U V : Config n) : Config n :=
  fun e => if e∈assigned then V e else U e

theorem frozen_full (assigned : Finset (Link n)) (U V : Config n)
    (h : ∀ e, e∉assigned → U e=V e) : frozenHybrid assigned U V = V := by
  funext e
  by_cases he:e∈assigned
  · simp [frozenHybrid,he]
  · simp [frozenHybrid,he,h e he]

@[simp] theorem frozen_empty (U V : Config n) : frozenHybrid ∅ U V = U := by
  funext e
  simp [frozenHybrid]

def maskFrozenFine (L : ℕ) (W : Config m) (U V : Config n)
    (assigned : Finset (Link n)) (F : CommonForest n) (d0 : ℝ) (χ : ℝ→ℝ) : Config n :=
  commonFine L W U (frozenHybrid assigned U V) F d0 χ

theorem maskFrozen_intact (L : ℕ) (W : Config m) (U V : Config n)
    (assigned : Finset (Link n)) (F : CommonForest n) (d0 : ℝ) (χ : ℝ→ℝ)
    (h : ∀ e, e∉assigned → U e=V e) :
    maskFrozenFine L W U V assigned F d0 χ = commonFine L W U V F d0 χ := by
  rw [maskFrozenFine,frozen_full assigned U V h]

/-- Strictly symbolic no-mask branch, not an evaluation of a repaired
reference followed by a guessed equality. -/
theorem maskFrozen_seedFree (L : ℕ) (W : Config m) (U V : Config n)
    (F : CommonForest n) (d0 : ℝ) (χ : ℝ→ℝ) :
    maskFrozenFine L W U V ∅ F d0 χ = rawColumn L W U F d0 χ := by
  rw [maskFrozenFine,frozen_empty,commonFine_exact]
  rfl

theorem maskFrozen_common_link_cap (L : ℕ) (W : Config m) (U V : Config n)
    (assigned : Finset (Link n)) (F : CommonForest n) (d0 : ℝ) (hd : 0≤d0)
    (χ : ℝ→ℝ) (hχ : ∀ s, 0≤χ s ∧ χ s≤1) (e : Link n) :
    chord (maskFrozenFine L W U V assigned F d0 χ e *
      (rawColumn L W U F d0 χ e)⁻¹) ≤ 4*d0 := by
  exact actualCommonTreeLinkCap L W U (frozenHybrid assigned U V) F d0 hd χ hχ e

theorem maskFrozen_plaquette_cap (L : ℕ) (hn:n=L*m) (W : Config m) (U V : Config n)
    (assigned : Finset (Link n)) (F : CommonForest n)
    (η d0 : ℝ) (hη:0≤η) (hd:0≤d0)
    (χ : ℝ→ℝ) (hχ : ∀ s, 0≤χ s ∧ χ s≤1)
    (hW:∀ y j i,j≠i→chord (plaquetteGroup W y j i)≤η)
    (x : Site n) (j i : Fin 4) (hne:j≠i) :
    chord (plaquetteGroup (maskFrozenFine L W U V assigned F d0 χ) x j i)≤η+8*d0 := by
  unfold maskFrozenFine commonFine
  rw [gaugeFramePlaquetteChord]
  exact repairedFinePlaquette L hn W (frozenHybrid assigned U V)
    (undoTree (frozenHybrid assigned U V) F) η d0 hη hd χ hχ hW x j i hne

theorem maskFrozen_straight_cap (L : ℕ) (hL:0<L) (hn:n=L*m)
    (W : Config m) (U V : Config n) (assigned : Finset (Link n)) (F : CommonForest n)
    (d0 : ℝ) (hd:0≤d0) (χ : ℝ→ℝ) (hχ : ∀ s, 0≤χ s ∧ χ s≤1)
    (hRoots:∀ y:Site m, F.root (fineCenter L hL hn y)=fineCenter L hL hn y)
    (y:Site m)(j:Fin 4):
    chord (signedTransport (maskFrozenFine L W U V assigned F d0 χ)
      (fineCenter L hL hn y) (List.replicate L (.inl j))*(W (y,j))⁻¹)≤2*(L:ℝ)*d0 := by
  let Vσ := frozenHybrid assigned U V
  have hr : ∀ v:Site m, relTree U Vσ F (fineCenter L hL hn v)=1 :=
    fun v=>relTree_root U Vσ F _ (hRoots v)
  have hu : ∀ v:Site m, undoTree Vσ F (fineCenter L hL hn v)=1 := by
    intro v
    simp [undoTree,F.rootPath _ (hRoots v),signedTransport]
  have hend : relTree U Vσ F
      (endSigned (fineCenter L hL hn y) (List.replicate L (.inl j)))=1 := by
    change relTree U Vσ F (straightEnd (fineCenter L hL hn y) j L)=1
    rw [fineCenterStraightEnd L hL hn]
    exact hr _
  change chord (signedTransport (gaugeFrame (relTree U Vσ F)
      (repairedFine L W Vσ (undoTree Vσ F) d0 χ))
      (fineCenter L hL hn y) (List.replicate L (.inl j))*(W (y,j))⁻¹)≤_
  rw [gaugeFrameRootRoute _ _ _ _ (hr y) hend]
  exact repairedFineStraight L hL hn W Vσ (undoTree Vσ F) d0 hd χ hχ y j hu

/-- Actual stored-link reads, including the reverse preceding
stored positive edge, are recorded before evaluating the word. -/
def storedStep (x:Site n) : Step → Link n
  | .inl i => (x,i)
  | .inr i => (retreat x i,i)

def storedPathRead (x:Site n) : List Step → Finset (Link n)
  | [] => ∅
  | s::p => insert (storedStep x s) (storedPathRead (stepEnd x s) p)

theorem transport_read_eq (U V : Config n) (x:Site n) (p:List Step)
    (h:∀ e∈storedPathRead x p, U e=V e) :
    signedTransport U x p=signedTransport V x p := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    rw [signedTransport,signedTransport,ih (stepEnd x s) (fun e he=>h e (by simp [storedPathRead,he]))]
    congr 1
    have he := h (storedStep x s) (by simp [storedPathRead])
    cases s with
    | inl i => simpa [storedStep,stepUnit] using he
    | inr i => simpa [storedStep,stepUnit] using congrArg Inv.inv he

def completeFineRead (F : CommonForest n) (e:Link n) : Finset (Link n) :=
  insert e (storedPathRead (F.root e.1) (F.route e.1) ∪
    storedPathRead (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2)))

theorem frozen_read_eq (assigned : Finset (Link n)) (U U' V V' : Config n)
    (F : CommonForest n) (e : Link n)
    (hu:∀ l∈completeFineRead F e,U l=U' l)
    (hv:∀ l∈completeFineRead F e,l∈assigned→V l=V' l) :
    ∀ l∈completeFineRead F e,
      frozenHybrid assigned U V l=frozenHybrid assigned U' V' l := by
  intro l hl
  by_cases hs:l∈assigned
  · simp [frozenHybrid,hs,hv l hl hs]
  · simp [frozenHybrid,hs,hu l hl]

/-- This is the direct native current link's same corrected read closure.
The two actual route frames, selected hybrid value, raw link and common
replica are identical because the original full footprint was held. -/
theorem maskFrozen_link_read_eq (L : ℕ) (W W' : Config m) (U U' V V' : Config n)
    (assigned : Finset (Link n)) (F : CommonForest n) (d0 : ℝ) (χ : ℝ→ℝ) (e:Link n)
    (hu:∀ l∈completeFineRead F e,U l=U' l)
    (hv:∀ l∈completeFineRead F e,l∈assigned→V l=V' l)
    (hW:(centeredReplica L W:Config n) e=(centeredReplica L W':Config n) e) :
    maskFrozenFine L W U V assigned F d0 χ e=
      maskFrozenFine L W' U' V' assigned F d0 χ e := by
  have hhy := frozen_read_eq assigned U U' V V' F e hu hv
  have h0 : undoTree U F e.1=undoTree U' F e.1 := by
    unfold undoTree
    rw [transport_read_eq U U' _ _ (fun l hl=>hu l (by simp [completeFineRead,hl]))]
  have h1 : undoTree U F (advance e.1 e.2)=undoTree U' F (advance e.1 e.2) := by
    unfold undoTree
    rw [transport_read_eq U U' _ _ (fun l hl=>hu l (by simp [completeFineRead,hl]))]
  have h2 : undoTree (frozenHybrid assigned U V) F e.1=
      undoTree (frozenHybrid assigned U' V') F e.1 := by
    unfold undoTree
    rw [transport_read_eq _ _ _ _ (fun l hl=>hhy l (by simp [completeFineRead,hl]))]
  have h3 : undoTree (frozenHybrid assigned U V) F (advance e.1 e.2)=
      undoTree (frozenHybrid assigned U' V') F (advance e.1 e.2) := by
    unfold undoTree
    rw [transport_read_eq _ _ _ _ (fun l hl=>hhy l (by simp [completeFineRead,hl]))]
  unfold maskFrozenFine
  simp only [commonFine_exact,gaugeFrame,clippedField]
  rw [h0,h1,h2,h3,hhy e (by simp [completeFineRead]),hW]

/-- Exact replica query: a noncrossing fine link asks no coarse
stored link at all; a crossing asks the actual parent link. -/
def replicaRead (L:ℕ)(e:Link n) : Finset (Link m) :=
  if crosses L e.1 e.2 then {(physicalParent L e.1,e.2)} else ∅

theorem replica_read_eq (L:ℕ)(W W':Config m)(e:Link n)
    (h:∀ l∈replicaRead L e,W l=W' l) :
    (centeredReplica L W:Config n) e=(centeredReplica L W':Config n) e := by
  unfold centeredReplica
  by_cases he:crosses L e.1 e.2
  · simp only [he,if_true]
    exact h _ (by simp [replicaRead,he])
  · simp [he]

/-- Exact original fixed-sector optional expansion. The same numerical
hybrid q_sigma is retained in EVERY separated alternative. Intact
selection implies all true external repair values are the raw ones.
This is a ring identity only, not a new physical ket on an off-sector
point or a new choice of any optional mask. -/
theorem guardedFrozenExpansion {R J:Type} [CommRing R] [DecidableEq J]
    (S:Finset J)(d:J→R)(b:R)(assigned:Finset (Link n))(U V:Config n)
    (q:Config n→R)
    (h:b*(∏ j∈S,d j)≠0→∀ e,e∉assigned→U e=V e) :
    (b*q V)*(∏ j∈S,d j)=
      ∑ T∈S.powerset,(b*q (frozenHybrid assigned U V))*(∏ j∈T,d j-1) := by
  have he : (b*q V)*(∏ j∈S,d j)=
      (b*q (frozenHybrid assigned U V))*(∏ j∈S,d j) := by
    by_cases hz:b*(∏ j∈S,d j)=0
    · calc
        _ = (b*(∏ j∈S,d j))*q V := by ring
        _ = (b*(∏ j∈S,d j))*q (frozenHybrid assigned U V) := by simp [hz]
        _ = _ := by ring
    · rw [frozen_full assigned U V (h hz)]
  have hp : (∏ j∈S,d j)=∑ T∈S.powerset,∏ j∈T,d j-1 := by
    simpa only [sub_add_cancel,Finset.prod_const_one,mul_one] using
      Finset.prod_add (fun j=>d j-1) (fun _=>1) S
  rw [he,hp,Finset.mul_sum]

end XuGap.ActualOriginalMaskFrozenCommonFineJan02
end
#print axioms XuGap.ActualOriginalMaskFrozenCommonFineJan02.maskFrozen_intact
#print axioms XuGap.ActualOriginalMaskFrozenCommonFineJan02.maskFrozen_seedFree
#print axioms XuGap.ActualOriginalMaskFrozenCommonFineJan02.maskFrozen_common_link_cap
#print axioms XuGap.ActualOriginalMaskFrozenCommonFineJan02.maskFrozen_plaquette_cap
#print axioms XuGap.ActualOriginalMaskFrozenCommonFineJan02.maskFrozen_straight_cap
#print axioms XuGap.ActualOriginalMaskFrozenCommonFineJan02.maskFrozen_link_read_eq

#print axioms XuGap.ActualOriginalMaskFrozenCommonFineJan02.replica_read_eq
#print axioms XuGap.ActualOriginalMaskFrozenCommonFineJan02.guardedFrozenExpansion
