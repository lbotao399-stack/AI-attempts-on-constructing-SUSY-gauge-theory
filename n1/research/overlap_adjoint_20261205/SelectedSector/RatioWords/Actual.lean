import RatioWords.Coupling

/-! Native (10.27) for the same admitted SU(2) tagged rows as (10.24) and (11.2), including the closed support detected by a nonzero ordered derivative. -/
namespace XuGap.RatioWords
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

variable {ι : Type} (O : Windows ι (Coordinate (l*m)))
    (mask : O.active = PhysicalWindows.activeSet (liveLinks l m (AxialCopies.center l) seeds tree r₀))


open OrderedLinks (successive regular sector_support directions_le common slots slots_le
  length all_orders Results rate logCost literal)

include ad bs sq margin costs hδ hσ lt routes step sample cap late sub sep test hv
  one hD tight hW mask in
theorem actual
    (nz : sector χ D W₀ t A₀ V (fun b => policy h b A₀) fine bonds ≠ 0 ∨
    ∃ n, ∃ z : Fin n → Link m → Fin 3 → ℝ,
      successive 1 (fun Z => sector χ D W₀ t A₀ Z (fun b => policy h b A₀) fine bonds) z V ≠ 0) :
    let w := slopeCap B₀ F C k s
    let A := ceiling 0 F C (linkCost 0) w s
    let hi := 1+colCost H 0 0 l B₀ A ρ Z * rowCost 0 0 l B₀ A ρ Z
    let d := G.actual cut δ σ V
    let Y := literal a G cut δ σ V A₀ seeds tree r₀ policy
    let μ := AxialCopies.floor l R F C d h
    Comparison O (Y V) (ρ/2/2) μ hi ∧
    ∃ hc : 0 < c₀,
      let T := colCost H 0 0 l B₀ A ρ Z * (SourceWeights.moment (ρ/2) 0 *
        forceCost χ hc 0 0 l B₀ A (amplitude B₀ F C k s) ρ Z k)
      ∀ r, ∀ hr : PhysicalWindows.radius l (ρ/2/2) μ hi ≤ r,
        Prepared O (Y V) t T (ρ/2/2) μ hi (by linarith [PhysicalWindows.threshold_le hr]) := by
  have nn : 0 ≤ coefficient l R F C s d₀ v W₀ := TreeSlice.coefficient_nn hW.le
  have hc := nn.trans_lt ((FrozenLog.larger nn).1.trans_le cap)
  have u : TreeSlice.Supported D W₀ t A₀ V (fun b => policy h b A₀) fine bonds := by
    rcases nz with val | ⟨n,z,d⟩
    · exact TreeSlice.supported χ hD hW ad.pos val
    exact sector_support (h := WindowLog.normalize t z) χ hD hW ad.pos
      (by rw [WindowLog.raw_derivative ad.pos]; exact d)
  have sec := TreeSlice.intact ad bs policy sample sq sub sep test hv one tight hW u
  obtain ⟨Y,b,e,f,pos,p⟩ := OrderedLinks.uniform lt zero_le_one (directions_le 0 0)
    ad bs sq margin costs hδ hσ routes χ step policy sample cap late sep O mask 0 hc sec
  obtain ⟨_,q⟩ := WeightedWindows.ground p pos
  have eu := e.eq_of_nhds
  have ej := f.eq_of_nhds
  rw [Function.comp_apply,HeldChart.left_center] at eu ej
  have src := fun i => WindowJets.cost (f := fun w => b w i) (p.force i)
  rw [ej] at src
  exact ⟨comparison O _ q eu p.constant src,hc,fun _ hr =>
    prepare O _ _ q eu p.constant src hr⟩

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.actual
