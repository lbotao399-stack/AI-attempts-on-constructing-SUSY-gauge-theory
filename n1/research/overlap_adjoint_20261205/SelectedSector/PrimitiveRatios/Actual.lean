import PrimitiveRatios.Realize

/-! The order-zero summation estimate and its twenty-radius physical locality on the same admitted rows. The second slice may change all data outside the displayed support. -/
namespace XuGap.PrimitiveRatios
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
    let A := LocalRows.ceiling 0 F C (linkCost 0) w s
    let hi := 1+colCost H 0 0 l B₀ A ρ Z * rowCost 0 0 l B₀ A ρ Z
    let d := G.actual cut δ σ V
    let Y := literal a G cut δ σ V A₀ seeds tree r₀ policy
    let μ := AxialCopies.floor l R F C d h
    let p₀ : LocalRatios.Slice a G cut δ σ r₀ ι := ⟨V,A₀,seeds,tree,policy,O,mask⟩
    ∃ hc : 0 < c₀,
      let T₀ := colCost H 0 0 l B₀ A ρ Z * (SourceWeights.moment (ρ/2) 0 *
        forceCost χ hc 0 0 l B₀ A (amplitude B₀ F C k s) ρ Z k)
      RatioSupport.Stage O (Y V) (ρ/2/2) μ hi T₀ ∧
      ∀ r : ℕ, 5 ≤ r → cut ≤ r → SourceWeights.inspect δ σ ≤ r → 2*(M+1)+B₀ ≤ r →
        r₀ ≤ r → ∀ hp : 0 ≤ (r:ℝ),
        ∀ {ι' L : Type} (p₁ : LocalRatios.Slice a G cut δ σ r₀ ι') {h' : H},
          LocalRatios.Admits p₁ h' F C R B₀ s t k d₀ v →
          ∀ (loc : L ↪ Coordinate (l*m)) (q : Step17Source.Occupied.Marked.RatioLabel (Coordinate (l*m)) L),
          Fields p₀ p₁ (RatioSupport.support (PhysicalWindows.cell l m (AxialCopies.center l)) 20 r loc q) →
            LocalRatios.Preserved (PhysicalWindows.roster l m r hp)
              (fullSelectedGram O (Y V)) (fullSelectedGram p₁.W p₁.literal)
              (fullSelectedSource O (Y V)) (fullSelectedSource p₁.W p₁.literal) loc q := by
  obtain ⟨hc,b⟩ := RatioSupport.actual lt ad bs sq margin costs hδ hσ routes χ step policy sample cap late
    sub sep test hv one hD tight hW O mask nz
  let p₀ : LocalRatios.Slice a G cut δ σ r₀ ι := ⟨V,A₀,seeds,tree,policy,O,mask⟩
  have u : LocalRatios.Admits p₀ h F C R B₀ s t k d₀ v := ⟨ad,step,sample⟩
  refine ⟨hc,b,?_⟩
  intro r hr hcut inspect size le hp ι' L p₁ h' w loc q f
  exact physical sq costs bs hδ hσ hr hcut inspect size p₀ p₁ loc q u w le f

end
end XuGap.PrimitiveRatios
#print axioms XuGap.PrimitiveRatios.actual
