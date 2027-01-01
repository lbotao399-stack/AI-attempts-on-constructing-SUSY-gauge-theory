import NativeStages.Reindex

/-! Keep the actual charged pair, its two original directions and all the individual short-distance witnesses. The intermediate trace test depends only on the selected Schwinger function. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace NativeStages

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}
variable {op : Selection P.R → Moves} {names : Names}

theorem charged (p : Tendsto m atTop atTop) (h : ChargedWave.Pair P names) :
    ChargedWave.Pair (program P m p) names := by
  intro s e
  obtain ⟨f,g,t,v,w,a,b,c,q,z⟩ := h (old P p s) e
  refine ⟨f,g,t,v,w,a,b,c,q,?_⟩
  exact (SparseRunning.raw_iff s 0 v w f g c t _).mpr
    ((SparseRunning.raw_iff (old P p s) 0 v w f g c t _).mp z)

theorem sectors (p : Tendsto m atTop atTop) (h : SectorFreeLimit P) :
    SectorFreeLimit (program P m p) :=
  fun s => h (old P p s)

theorem frames (p : Tendsto m atTop atTop) (h : FrameRotations.Staged P) :
    FrameRotations.Staged (program P m p) :=
  ⟨fun s => h.1 (old P p s),fun s => h.2 (old P p s)⟩

end NativeStages

#print axioms NativeStages.charged
#print axioms NativeStages.sectors
#print axioms NativeStages.frames
