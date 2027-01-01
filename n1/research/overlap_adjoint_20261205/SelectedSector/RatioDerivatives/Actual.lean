import RatioDerivatives.Band

/-! From the original selected affine Gram and force on a supported sector or a nonzero raw derivative of that sector. Masks and discrete selection data remain fixed. -/
namespace XuGap.RatioDerivatives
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
    {d₀ v c₀ W₀ : ℝ} (step : t ≤ TreeSlice.band F C s (16*B₀*k) d₀ v)
    (policy : H → Link m → Config (l*m) → SU2)
    (sample : ∀ i b A, obeys (a.bond i b) A d₀ v (policy i b A))
    (cap : FrozenLog.ceiling (TreeSlice.coefficient l R F C s d₀ v W₀) ≤ c₀) (late : t ≤ FrozenLog.delay c₀)
    (sub : locations l V δ fine bonds ⊆ seeds)
    (sep : (↑(2*(M+1)+B₀):ℝ) ≤ 10*r₀) (test : 0 < d₀) (hv : 0 < v)
    (one : ∀ e ∈ tree, A₀ e = 1) (hD : 0 < D) (tight : 2*D ≤ 1) (hW : 0 < W₀)

variable {ι : Type} (O : Windows ι (Coordinate (l*m)))
    (mask : O.active = PhysicalWindows.activeSet (liveLinks l m (AxialCopies.center l) seeds tree r₀))


open OrderedLinks (successive regular sector_support directions_le uniform common slots slots_le
  length all_orders Results logCost literal)
open WindowLog (normalize normalized raw_derivative)

include ad bs sq margin costs hδ hσ lt hw routes step sample cap late sub sep test hv
  one hD tight hW mask in
theorem charts (N P : ℕ) {t₀ : ℝ} (scale : t₀ ≤ t*W)
    (nz : sector χ D W₀ t A₀ V (fun b => policy h b A₀) fine bonds ≠ 0 ∨
    ∃ n, ∃ z : Fin n → Link m → Fin 3 → ℝ,
      successive 1 (fun Z => sector χ D W₀ t A₀ Z (fun b => policy h b A₀) fine bonds) z V ≠ 0) :
    let Q := P*N
    let w := slopeCap B₀ F C k s
    let A := ceiling N F C (linkCost N) w s
    let B := amplitude B₀ F C k s
    let r := ColumnWeights.rate N Q 1 (LocalRows.rate N F C B₀ Q w 1 s) + frozenRate N 1
    let c := colCost H N Q l B₀ A ρ Z
    let price := 1+c*rowCost N Q l B₀ A ρ Z
    let A₀' := ceiling 0 F C (linkCost 0) w s
    let hi := 1+colCost H 0 0 l B₀ A₀' ρ Z * rowCost 0 0 l B₀ A₀' ρ Z
    let d := G.actual cut δ σ V
    let Y := literal a G cut δ σ V A₀ seeds tree r₀ policy
    let μ := AxialCopies.floor l R F C d h

    ∃ hc : 0 < c₀, Charts l m N P V t t₀
        (OrderedLinks.rate N (r+r) (logCost N N * W)) (ρ/2/2) μ hi
        (SourceWeights.moment (ρ/2/2) (Q*N)*price)
        (c*(SourceWeights.moment (ρ/2) (Q*N)*forceCost χ hc N Q l B₀ A B ρ Z k))
        (fullSelectedGram O ∘ Y) (fullSelectedSource O ∘ Y) := by
  have nn : 0 ≤ TreeSlice.coefficient l R F C s d₀ v W₀ := TreeSlice.coefficient_nn hW.le
  have hc := nn.trans_lt ((FrozenLog.larger nn).1.trans_le cap)
  have u : TreeSlice.Supported D W₀ t A₀ V (fun b => policy h b A₀) fine bonds := by
    rcases nz with val | ⟨n,z,d⟩
    · exact TreeSlice.supported χ hD hW ad.pos val
    exact sector_support (h := normalize t z) χ hD hW ad.pos
      (by rw [raw_derivative ad.pos]; exact d)
  have sec := TreeSlice.intact ad bs policy sample sq sub sep test hv one tight hW u
  have charts (x : Site m) := uniform lt zero_le_one (directions_le (P*N) x)
    ad bs sq margin costs hδ hσ routes χ step policy sample cap late sep O mask N hc sec
  refine ⟨hc,fun n le o z hz => ?_⟩
  have q := common ad.pos lt hw (slots_le (normalized ad.pos scale hz)) charts
  rw [length,max_eq_left le] at q
  exact q

include ad bs sq margin costs hδ hσ lt hw routes step sample cap late sub sep test hv
  one hD tight hW mask in
theorem actual (N P : ℕ) {t₀ : ℝ} (scale : t₀ ≤ t*W)
    (nz : sector χ D W₀ t A₀ V (fun b => policy h b A₀) fine bonds ≠ 0 ∨
    ∃ n, ∃ z : Fin n → Link m → Fin 3 → ℝ,
      successive 1 (fun Z => sector χ D W₀ t A₀ Z (fun b => policy h b A₀) fine bonds) z V ≠ 0) :
    let Q := P*N
    let w := slopeCap B₀ F C k s
    let A := ceiling N F C (linkCost N) w s
    let B := amplitude B₀ F C k s
    let r := ColumnWeights.rate N Q 1 (LocalRows.rate N F C B₀ Q w 1 s) + frozenRate N 1
    let c := colCost H N Q l B₀ A ρ Z
    let price := 1+c*rowCost N Q l B₀ A ρ Z
    let A₀' := ceiling 0 F C (linkCost 0) w s
    let hi := 1+colCost H 0 0 l B₀ A₀' ρ Z * rowCost 0 0 l B₀ A₀' ρ Z
    let d := G.actual cut δ σ V
    let Y := literal a G cut δ σ V A₀ seeds tree r₀ policy
    let μ := AxialCopies.floor l R F C d h
    ∃ hc : 0 < c₀, Stage l m N P V t₀
        (OrderedLinks.rate N (r+r) (logCost N N * W)) (ρ/2/2) μ hi
        (SourceWeights.moment (ρ/2/2) (Q*N)*price)
        (c*(SourceWeights.moment (ρ/2) (Q*N)*forceCost χ hc N Q l B₀ A B ρ Z k))
        (fullSelectedGram O ∘ Y) (fullSelectedSource O ∘ Y) := by
  obtain ⟨hc,u⟩ := charts lt hw ad bs sq margin costs hδ hσ routes χ step policy sample
    cap late sub sep test hv one hD tight hW O mask N P scale nz
  exact ⟨hc,stage ad.pos u⟩

end
end XuGap.RatioDerivatives
#print axioms XuGap.RatioDerivatives.charts
#print axioms XuGap.RatioDerivatives.actual
