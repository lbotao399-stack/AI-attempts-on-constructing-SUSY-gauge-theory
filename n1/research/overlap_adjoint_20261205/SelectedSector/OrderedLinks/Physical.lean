import OrderedLinks.Common

/-! Recover the canonical charts from sector support. Require no new nonzero sector derivative after a change of coordinates. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open ColumnWeights (Precision project colCost rowCost forceCost precisionPrice envelope response frozenRate)

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau Jet)
open SourceWeights (Kernels Costs required)
open ActualSelectedGramWindowBinding851 (fullSelectedGram fullSelectedSource)
open Sprint19 (Rows Windows)
open PatchGap (rot adj coord)
open TreeSlice (travel)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P : ℕ} {x : E} {t D A B W α ρ : ℝ} {f g : E → ℝ}
    {m n l : ℕ} [NeZero m] [NeZero n] [NeZero l] {u v : E → SU2}
    {U : E → Config n} {z : Site n} {p : List Step}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open AxialCopies (cell copied)
open HeldChart (left)
open LocalRows (tau_nn tau_move)
variable {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {V : Config m}
    {o : ActualNativeFaceSelectorBall851.Site m} (hw : 0 ≤ W) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)

open WindowJets (marked)
open WickJets (priced)
variable {cut : ℕ} {b : Site m} (hρ : 0 < ρ)

open AxialCopies (Geometry Terms Admitted Bonds Squares entries)
open PhysicalWindows (Coordinate liveLinks parents keep held)
open PatchGap (Bond Data Plaquette potential rows oriented)
variable {H S T J K I : Type}
    [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {d : Terms H l m}
    {tree live : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B₀ M : ℕ} {s : Finset (Bond S T I)} {k δ r₀ w : ℝ} {h i : H}
    {e : Link m} {q q' : Plaquette (l*m)} {c : Fin 3} {j : Fin 2}
    {X : E → Data H (l*m) m} {Z : ℝ}

variable {G : Kernels H l m} {σ : ℝ}
variable (ad : Admitted a (G.actual cut δ σ V) V seeds h F C R B₀ s t δ r₀ k)
    (bs : Bonds a F C R s) (sq : Squares a M) {u : Link (l*m)}

variable [Fintype H] (margin : max ((M:ℝ)+2) ((B₀:ℝ)+1) + required l cut δ σ ≤ 10*r₀)

variable (costs : Costs a G cut ρ Z) (hδ : 0 < δ) (hσ : 0 < σ)
open AxialCopies (slopeCap)
open LocalRows (ceiling linkCost amplitude)

open TreeSlice (band obeys sector locations coefficient tagged)
open FrozenLog (Profile trueLog offset)
variable (routes : AxialCopies.Paths l m tree) (χ : Profile)
    {A₀ : Config (l*m)} {fine : Finset (Plaquette (l*m))} {bonds : Finset (Link m)}
    {d₀ v c₀ W₀ : ℝ} (step : t ≤ band F C s (16*B₀*k) d₀ v)
    (policy : H → Link m → Config (l*m) → SU2)
    (sample : ∀ i b A, obeys (a.bond i b) A d₀ v (policy i b A))
    (cap : FrozenLog.ceiling (coefficient l R F C s d₀ v W₀) ≤ c₀) (late : t ≤ FrozenLog.delay c₀)
    (sub : locations l V δ fine bonds ⊆ seeds)
    (sep : (↑(2*(M+1)+B₀):ℝ) ≤ 10*r₀) (test : 0 < d₀) (hv : 0 < v)
    (one : ∀ e ∈ tree, A₀ e = 1) (hD : 0 < D) (tight : 2*D ≤ 1) (hW : 0 < W₀)

variable [HasContDiffBump E] {ι : Type} (O : Windows ι (Coordinate (l*m)))
    (mask : O.active = PhysicalWindows.activeSet (liveLinks l m (AxialCopies.center l) seeds tree r₀))

def literal (a : Geometry H l m S T J K I) (G : Kernels H l m)
    (cut : ℕ) (δ σ : ℝ) (V : Config m) (A₀ : Config (l*m))
    (seeds : Finset (ActualNativeFaceSelectorBall851.Site m)) (tree : Finset (Link (l*m)))
    (r₀ : ℝ) (policy : H → Link m → Config (l*m) → SU2) (Z : Config m) :=
  let live := liveLinks l m (AxialCopies.center l) seeds tree r₀
  let fixed := PhysicalWindows.frozen l m (AxialCopies.center l) seeds tree r₀
  let read := fun j : Coordinate (l*m) => HeldChart.logarithm
    (fundamental (A₀ j.1 * (copied l (AxialCopies.center l) Z j.1)⁻¹)) j.2
  keep live (potential a.read) (held fixed read
    (rows (tagged a policy (G.fixed cut δ σ V Z) Z)))

include ad bs sq margin costs hδ hσ lt hw le routes step sample cap late sep mask in
theorem physical (N : ℕ) (hc : 0 < c₀)
    (sec : TreeSlice.Sector a h s A₀ V (fun b => policy h b A₀) tree seeds fine bonds
      F C R B₀ M t δ D W₀ d₀ v r₀) :
    let live := liveLinks l m (AxialCopies.center l) seeds tree r₀
    let w := slopeCap B₀ F C k s
    let A := ceiling N F C (linkCost N) w s
    let B := amplitude B₀ F C k s
    let r := ColumnWeights.rate N P W (LocalRows.rate N F C B₀ P w W s) + frozenRate N W
    let c := colCost H N P l B₀ A ρ Z
    let price := 1+c*rowCost N P l B₀ A ρ Z
    let d := G.actual cut δ σ V
    let Y := literal a G cut δ σ V A₀ seeds tree r₀ policy
    Realizes N t (r+r) (fun z => tau P o (project z))
      (PhysicalWindows.distance l m (AxialCopies.center l)) (ρ/2/2)
      (AxialCopies.floor l R F C d h) price
      (SourceWeights.moment (ρ/2/2) (P*N)*price)
      (c*(SourceWeights.moment (ρ/2) (P*N)*forceCost χ hc N P l B₀ A B ρ Z k))
      (precisionPrice N P (ρ/2) ((ColumnWeights.anchored a).atRow ∘ Subtype.val)
        (envelope l m (ColumnWeights.anchored a) live ρ (response N P B₀ A ρ Z)))
      ((fullSelectedGram O ∘ Y) ∘ left L V t) ((fullSelectedSource O ∘ Y) ∘ left L V t) := by
  have room : (↑(2*M+1):ℝ) ≤ 10*r₀ :=
    (Nat.cast_le.mpr (by omega : 2*M+1 ≤ 2*(M+1)+B₀)).trans sep
  obtain ⟨frame,p⟩ := SourceWeights.common (E := E) lt ad bs sq margin costs hδ hσ room tree
  obtain ⟨centered,germ,u⟩ := p N P o W L hw le
  obtain ⟨Y,eq,pos,q⟩ := ColumnWeights.secured sq ad routes u centered χ A₀ hc le O mask
  have id₀ := TreeSlice.identity routes χ ad step policy sample L
    (fun y => G.fixed cut δ σ V (left L V t y)) sec cap late
  have same : Y =ᶠ[𝓝 0] (literal a G cut δ σ V A₀ seeds tree r₀ policy) ∘ left L V t := by
    refine eq.trans (EventuallyEq.trans ?_ id₀.symm)
    filter_upwards [germ] with y hy
    rw [hy]
  exact ⟨_,_,same.fun_comp (fullSelectedGram O),same.fun_comp (fullSelectedSource O),pos,q⟩

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.literal
#print axioms XuGap.OrderedLinks.physical
