import ColumnWeights.Anchors

/-! Use the actual retained rows and the floor of the distinguished positive channel. The same smooth extension carries the unshifted source, the matrix and every principal domain. -/
namespace XuGap.ColumnWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open WindowJets (marked Prices RowsAt)
open LocalRows (tau tau_nn)
open SourceWeights (Estimates moment)
open AxialCopies (Geometry Squares cell center root)
open PatchGap (Label Plaquette potential Data rows)
open PhysicalWindows (Coordinate parents keep held distance)
open ActualSelectedGramWindowBinding851 (fullSelectedGram fullSelectedSource)
open Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P B₀ M l m : ℕ} [NeZero l] [NeZero m]
    {t D A B W ρ Z k : ℝ}
    {H S T J K I : Type} [Fintype H] [Fintype S] [Fintype T]
    [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {live fixed : Finset (Link (l*m))}
    {o : ActualNativeFaceSelectorBall851.Site m} {X : E → Data H (l*m) m}
    (b : Estimates N a live X P B₀ o t W D A B ρ Z k)
    (sq : Squares a M)

open AxialCopies (Admitted Paths entries)
open PhysicalWindows (activeSet liveLinks frozen)
open FrozenLog (Profile offset)
open Sprint19 (Rows Windows)

variable [HasContDiffBump E] {F C R : ℕ} {s : Finset (PatchGap.Bond S T I)}
    {h : H} {d : AxialCopies.Terms H l m} {Y : Config m} {tree : Finset (Link (l*m))}
    {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)} {δ r : ℝ}
    (ad : Admitted a d Y seeds h F C R B₀ s t δ r k) (routes : Paths l m tree)
    (u : Estimates N a (liveLinks l m (center l) seeds tree r) X P B₀ o t W D A B ρ Z k)
    (same : X 0 = entries a d Y)
    (χ : Profile) (U : Config (l*m))
    {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {c₀ : ℝ}
    (hc : 0 < c₀) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)
    {ι : Type} (O : Windows ι (Coordinate (l*m)))
    (mask : O.active = activeSet (liveLinks l m (center l) seeds tree r))

include sq ad routes u same le mask in
theorem secured :
    let live := liveLinks l m (center l) seeds tree r
    let fixed := frozen l m (center l) seeds tree r
    let v := rate N P W D + frozenRate N W
    let c := colCost H N P l B₀ A ρ Z
    let hi := 1+c*rowCost N P l B₀ A ρ Z
    ∃ V' : E → Rows (Coordinate (l*m)) (parents live (potential a.read)),
      V' =ᶠ[𝓝 0] (fun w => keep live (potential a.read)
        (held fixed (offset χ U Y L c₀ t w) (rows (X w)))) ∧
      (∀ w, (fullSelectedGram O (V' w)).PosDef) ∧
      Precision N (0:E) t (v+v) (fun z => tau P o (project z)) (distance l m (center l))
        (ρ/2/2) (AxialCopies.floor l R F C d h) hi (moment (ρ/2/2) (P*N)*hi)
        (c*(moment (ρ/2) (P*N)*forceCost χ hc N P l B₀ A B ρ Z k))
        (fun w => fullSelectedGram O (V' w)) (fun w => fullSelectedSource O (V' w))
        (precisionPrice N P (ρ/2) ((anchored a).atRow ∘ Subtype.val)
          (envelope l m (anchored a) live ρ (response N P B₀ A ρ Z))) := by
  have v := held_rows (anchored_rows u) ad.odd (initial a) (anchored_squares sq)
    χ U Y hc le (frozen l m (center l) seeds tree r)
  have p := summed (anchored_rows u) ad.odd (initial a) (anchored_squares sq)
  have h₀ := AxialCopies.floor_range (l := l) (R := R) (F := F) (C := C) (d := d) (h := h)
  apply v.realize p (half_pos u.decay) O h₀.1 h₀.2
  rw [same]
  exact AxialCopies.gap ad routes mask _

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.secured
