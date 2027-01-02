import PhysicalBlocks.Center

/-! Evaluate order and weight zero separately on the same true-log germ. The admissible midpoint radius and spectral interval are independent of the requested order, origin, direction family and polynomial exponent. -/
namespace XuGap.PhysicalBlocks
noncomputable section
open scoped BigOperators
open ColumnWeights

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

open AxialCopies (center cell copied)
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
    (mask : O.active = PhysicalWindows.activeSet (liveLinks l m (center l) seeds tree r₀))

include ad bs sq margin costs hδ hσ lt hw le routes step sample cap late sub sep test hv one hD tight hW mask in
theorem uniform (N : ℕ) (nz : sector χ D W₀ t A₀ V (fun b => policy h b A₀) fine bonds ≠ 0 ∨
    ∃ n, iteratedFDeriv ℝ n
      (fun y => sector χ D W₀ t A₀ (left L V t y) (fun b => policy h b A₀) fine bonds) 0 ≠ 0) :
    let live := liveLinks l m (center l) seeds tree r₀
    let heldSet := PhysicalWindows.frozen l m (center l) seeds tree r₀
    let w := slopeCap B₀ F C k s
    let A := ceiling N F C (linkCost N) w s
    let B := amplitude B₀ F C k s
    let r := rate N P W (LocalRows.rate N F C B₀ P w W s) + frozenRate N W
    let c := colCost H N P l B₀ A ρ Z
    let price := 1+c*rowCost N P l B₀ A ρ Z
    let A₀' := ceiling 0 F C (linkCost 0) w s
    let hi := 1+colCost H 0 0 l B₀ A₀' ρ Z * rowCost 0 0 l B₀ A₀' ρ Z
    let Y := fun y => G.fixed cut δ σ V (left L V t y)
    let d := G.actual cut δ σ V
    ∃ hc : 0 < c₀, ∃ V' : E → Rows (Coordinate (l*m)) (parents live (potential a.read)),
      V' =ᶠ[𝓝 0] (fun y => keep live (potential a.read) (held heldSet (trueLog (t := t) A₀ V L y)
        (rows (tagged a policy (Y y) (left L V t y))))) ∧
      (∀ y, (fullSelectedGram O (V' y)).PosDef) ∧
      Precision N (0:E) t (r+r) (fun z => tau P o (project z))
        (PhysicalWindows.distance l m (center l)) (ρ/2/2) (AxialCopies.floor l R F C d h) hi
        (SourceWeights.moment (ρ/2/2) (P*N)*price)
        (c*(SourceWeights.moment (ρ/2) (P*N)*forceCost χ hc N P l B₀ A B ρ Z k))
        (fun y => fullSelectedGram O (V' y)) (fun y => fullSelectedSource O (V' y))
        (precisionPrice N P (ρ/2) ((anchored a).atRow ∘ Subtype.val)
          (envelope l m (anchored a) live ρ (response N P B₀ A ρ Z))) ∧
      ∀ r' : ℝ, ∀ hr : PhysicalWindows.radius l (ρ/2/2)
        (AxialCopies.floor l R F C d h) hi ≤ r',
      WeightedWindows.Results N P o (0:E) t (r+r) (ρ/2/2) (AxialCopies.floor l R F C d h) hi
        (SourceWeights.moment (ρ/2/2) (P*N)*price)
        (c*(SourceWeights.moment (ρ/2) (P*N)*forceCost χ hc N P l B₀ A B ρ Z k))
        r' (by linarith [PhysicalWindows.threshold_le hr])
        (fun y => fullSelectedGram O (V' y)) (fun y => fullSelectedSource O (V' y)) := by
  obtain ⟨hc,V',same,pos,p⟩ := ColumnWeights.physical lt hw le ad bs sq margin costs hδ hσ
    routes χ step policy sample cap late sub sep test hv one hD tight hW O mask N nz
  obtain ⟨W',hw',le'⟩ := flat_rate o L
  obtain ⟨_,V₀,same₀,_,g⟩ := ColumnWeights.physical lt hw' le' ad bs sq margin costs hδ hσ
    routes χ step policy sample cap late sub sep test hv one hD tight hW O mask 0 nz
  have e := (same.trans same₀.symm).eq_of_nhds
  have q := reuse p g (congrArg (fullSelectedGram O) e)
  exact ⟨hc,V',same,pos,q,fun _ hr => WeightedWindows.physical q pos hr⟩

end
end XuGap.PhysicalBlocks
#print axioms XuGap.PhysicalBlocks.uniform
