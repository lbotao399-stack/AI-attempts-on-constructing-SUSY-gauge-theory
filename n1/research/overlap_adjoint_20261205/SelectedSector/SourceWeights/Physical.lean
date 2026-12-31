import SourceWeights.Common

/-! Under either physical sector trigger, the array with the original tagged policies and true logarithms agrees as a germ with the array carrying all local, transported and subtraction estimates. -/
namespace XuGap.SourceWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau Jet)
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

variable {loc : Site n → Site m} (proj : Projects loc) (vel : Carries N x t D P o loc U)
    {y : Site m} {r : ℕ}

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
open LocalRows (rate ceiling linkCost amplitude)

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

include ad bs sq margin costs hδ hσ lt hw le routes step sample cap late sub sep test hv one hD tight hW in
theorem physical (N : ℕ) (nz : sector χ D W₀ t A₀ V (fun b => policy h b A₀) fine bonds ≠ 0 ∨
    ∃ n, iteratedFDeriv ℝ n
      (fun y => sector χ D W₀ t A₀ (left L V t y) (fun b => policy h b A₀) fine bonds) 0 ≠ 0) :
    let live := liveLinks l m (center l) seeds tree r₀
    let heldSet := PhysicalWindows.frozen l m (center l) seeds tree r₀
    let w := slopeCap B₀ F C k s
    let Y := fun y => G.fixed cut δ σ V (left L V t y)
    ∃ X : E → Data H (l*m) m, X 0 = entries a (G.actual cut δ σ V) V ∧
      Estimates N a live X P B₀ o t W (rate N F C B₀ P w W s)
        (ceiling N F C (linkCost N) w s) (amplitude B₀ F C k s) ρ Z k ∧
      (fun y => keep live (potential a.read) (held heldSet (trueLog (t := t) A₀ V L y)
        (rows (tagged a policy (Y y) (left L V t y))))) =ᶠ[𝓝 0]
      (fun y => keep live (potential a.read) (held heldSet (offset χ A₀ V L c₀ t y) (rows (X y)))) := by
  have room : (↑(2*M+1):ℝ) ≤ 10*r₀ := (Nat.cast_le.mpr (by omega : 2*M+1 ≤ 2*(M+1)+B₀)).trans sep
  obtain ⟨frame,p⟩ := common (E := E) lt ad bs sq margin costs hδ hσ room tree
  obtain ⟨centered,germ,all⟩ := p N P o W L hw le
  let Y := fun y => G.fixed cut δ σ V (left L V t y)
  refine ⟨_,centered,all,?_⟩
  rcases nz with n|⟨n,z⟩
  · refine (TreeSlice.physical routes χ ad bs step policy sample L Y cap late sq sub sep test hv one
      hD tight hW n).trans ?_
    filter_upwards [germ] with y hy
    rw [hy]
  refine (TreeSlice.physical_derivative routes χ ad bs step policy sample L Y cap late sq sub sep test hv one
    hD tight hW z).trans ?_
  filter_upwards [germ] with y hy
  rw [hy]

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.physical
