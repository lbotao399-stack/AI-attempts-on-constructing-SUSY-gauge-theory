import LocalRows.Joint

/-! A retained physical array on either a nonzero sector or a nonzero sector derivative. The original predictor policies and true logarithms are on the left. The smooth representatives and quantitative local estimates use the very same moving array. -/
namespace XuGap.LocalRows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open HeldChart (speed)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {x : E} {t D A B : ℝ} {f : E → Y} {g : E → Z}

open AxialCopies (Geometry Terms Admitted Bonds Squares center frame copied entries slopeCap
  predict orient output)
open PhysicalWindows (Coordinate liveLinks parents keep held)
open PatchGap (Bond Data Plaquette potential coord gauge rows)
open ActualNativeFaceSelectorBall851 hiding Site
variable {l m : ℕ} [NeZero l] [NeZero m] {H S T J K I : Type}
    [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {d : Terms H l m} {V : Config m}
    {G : H → Link m → Site (l*m) → SU2}
    {tree live : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B₀ M : ℕ} {s : Finset (Bond S T I)} {k δ r w : ℝ} {h i : H}
    {b : Link m} {p p' : Plaquette (l*m)} {α : Fin 3} {j : Fin 2}

open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (distance_add distance_reverse distance_self)
open AxialCopies (cell)
open HeldChart (left)
variable {P : ℕ} {o : ActualNativeFaceSelectorBall851.Site m}
    {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {y z : Site m} {W : ℝ}

variable (q : Admitted a d V seeds h F C R B₀ s t δ r k) (bs : Bonds a F C R s)
    (sq : Squares a M) (margin : (↑(2*M+1):ℝ) ≤ 10*r)
    (lt : t ≤ 1) (hw : 0 ≤ W) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)
    (Y : E → Terms H l m) (inside : Inside a (liveLinks l m (center l) seeds tree r) G F C w V)

open TreeSlice (band obeys sector locations coefficient tagged)
open FrozenLog (Profile trueLog offset)
variable [Fintype H] (routes : AxialCopies.Paths l m tree) (χ : Profile)
    {U : Config (l*m)} {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}
    {d₀ v c W₀ : ℝ} (step : t ≤ band F C s (16*B₀*k) d₀ v)
    (policy : H → Link m → Config (l*m) → SU2)
    (sample : ∀ i b A, obeys (a.bond i b) A d₀ v (policy i b A))
    (cap : FrozenLog.ceiling (coefficient l R F C s d₀ v W₀) ≤ c) (late : t ≤ FrozenLog.delay c)
    (sub : locations l V δ fine block ⊆ seeds)
    (sep : (↑(2*(M+1)+B₀):ℝ) ≤ 10*r) (hd : 0 < d₀) (hv : 0 < v)
    (one : ∀ e ∈ tree, U e = 1) (hD : 0 < D) (tight : 2*D ≤ 1) (hW : 0 < W₀)

include q bs sq lt hw le routes step sample cap late sub sep hd hv one hD tight hW in
theorem physical (N : ℕ) (nz : sector χ D W₀ t U V (fun b => policy h b U) fine block ≠ 0 ∨
    ∃ n, iteratedFDeriv ℝ n
      (fun y => sector χ D W₀ t U (left L V t y) (fun b => policy h b U) fine block) 0 ≠ 0) :
    let live := liveLinks l m (center l) seeds tree r
    let fixed := PhysicalWindows.frozen l m (center l) seeds tree r
    let v := slopeCap B₀ F C k s
    ∃ X : E → Data H (l*m) m, X 0 = entries a (Y 0) V ∧
      Bounds N a live X P o t (rate N F C B₀ P v W s)
        (ceiling N F C (linkCost N) v s) (amplitude B₀ F C k s) ∧
      (fun y => keep live (potential a.read) (held fixed (trueLog (t := t) U V L y)
        (rows (tagged a policy (Y y) (left L V t y))))) =ᶠ[𝓝 0]
      (fun y => keep live (potential a.read) (held fixed (offset χ U V L c t y) (rows (X y)))) := by
  have m₀ : (↑(2*M+1):ℝ) ≤ 10*r := (Nat.cast_le.mpr (by omega : 2*M+1 ≤ 2*(M+1)+B₀)).trans sep
  obtain ⟨G,_,p⟩ := joint (E := E) q bs sq m₀ lt tree
  obtain ⟨e,f,u⟩ := p N P o W L Y hw le
  refine ⟨_,e,u,?_⟩
  rcases nz with n|⟨n,a₀⟩
  · refine (TreeSlice.physical routes χ q bs step policy sample L Y cap late sq sub sep hd hv one
      hD tight hW n).trans ?_
    filter_upwards [f] with y hy
    rw [hy]
  refine (TreeSlice.physical_derivative routes χ q bs step policy sample L Y cap late sq sub sep hd hv one
    hD tight hW a₀).trans ?_
  filter_upwards [f] with y hy
  rw [hy]

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.physical
