import TreeSlice.Input

/-! Simultaneously discharge the local small-log and minimizing-branch tests from the nonzero physical product. The selected rows, sectors and samples are held fixed along the left-coordinate germ. -/
namespace XuGap.TreeSlice
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open PatchGap (word letters letter gauge transport)
open AxialCopies (distance distance_one triangle left_iso right_iso)
open Filter Topology
open scoped Matrix.Norms.Operator
variable {n : ℕ} [NeZero n] {x y : Site n} {p : List Step}
    {g : Site n → SU2} {U : Config n} {δ : ℝ}

open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (Paths source center cell cell_advance crosses bond copied axial lowerCorner face)
variable {l m : ℕ} [NeZero l] [NeZero m] {R : ℕ}
    {tree : Finset (Link (l*m))} {e : Link (l*m)} (a : Paths l m tree)
    {A : Config (l*m)} {V : Config m}

open FrozenLog (Profile)
open PatchGap (Plaquette)
open AxialCopies (incident bad)
variable (χ : Profile) {Q : Config m} {t D W r : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}

open OccupiedCover (distance_add distance_reverse distance_self)
open PhysicalWindows (liveLinks parents)
variable {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {B M : ℕ} {f : Link (l*m)}

open AxialCopies (Bonds Geometry Squares)
open PatchGap (Bond Label potential)
variable {S T J K I H : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {F C : ℕ} {s : Finset (Bond S T I)} {h : H} {j : Geometry H l m S T J K I}

    {d v c : ℝ}

open AxialCopies (Admitted Terms orient)
open PatchGap (rightRead)
variable [Fintype H] {k : ℝ} {Z : Terms H l m}
    (q : Admitted j Z V seeds h F C R B s t δ r k)
    (ws : Bonds j F C R s)
    (small : t ≤ band F C s (16*B*k) d v)
    {i : H} {b : Link m} {α : Fin 3}

open PatchGap (Data coeff constant coord rows)
open AxialCopies (entries)
variable (P : H → Link m → Config (l*m) → SU2)
    (sample : ∀ i b U, obeys (j.bond i b) U d v (P i b U))

open PhysicalWindows (keep held activeSet Coordinate frozen)
open FrozenLog (offset trueLog)
open HeldChart (left)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Link m → E →L[ℝ] (Fin 3 → ℝ)) (Y : E → Terms H l m)
    (sec : Sector j h s A V Q tree seeds fine block F C R B M t δ D W d v r)
    (cap : FrozenLog.ceiling (coefficient l R F C s d v W) ≤ c) (late : t ≤ FrozenLog.delay c)

variable (sq : Squares j M) (sub : locations l V δ fine block ⊆ seeds)
    (margin : (↑(2*(M+1)+B):ℝ) ≤ 10*r)
    (hd : 0 < d) (hv : 0 < v) (one : ∀ e ∈ tree, A e = 1)
    (hD : 0 < D) (tight : 2*D ≤ 1) (hw : 0 < W)


include a q ws small sample cap late sq sub margin hd hv one hD tight hw in
theorem physical (nz : sector χ D W t A V (fun b => P h b A) fine block ≠ 0) :
    (fun x => keep (liveLinks l m (center l) seeds tree r) (potential j.read)
      (held (frozen l m (center l) seeds tree r) (trueLog (t := t) A V L x)
        (rows (tagged j P (Y x) (left L V t x))))) =ᶠ[𝓝 0]
    (fun x => keep (liveLinks l m (center l) seeds tree r) (potential j.read)
      (held (frozen l m (center l) seeds tree r) (offset χ A V L c t x)
        (rows (entries j (Y x) (left L V t x))))) :=
  identity a χ q small P sample L Y
    (prepare χ q ws P sample sq sub margin hd hv one hD tight hw nz) cap late

include a q ws small sample cap late sq sub margin hd hv one hD tight hw in
theorem physical_derivative {n : ℕ}
    (nz : iteratedFDeriv ℝ n
      (fun x => sector χ D W t A (left L V t x) (fun b => P h b A) fine block) 0 ≠ 0) :
    (fun x => keep (liveLinks l m (center l) seeds tree r) (potential j.read)
      (held (frozen l m (center l) seeds tree r) (trueLog (t := t) A V L x)
        (rows (tagged j P (Y x) (left L V t x))))) =ᶠ[𝓝 0]
    (fun x => keep (liveLinks l m (center l) seeds tree r) (potential j.read)
      (held (frozen l m (center l) seeds tree r) (offset χ A V L c t x)
        (rows (entries j (Y x) (left L V t x))))) := by
  have k := fixed χ (Y := left L V t) hD hw q.pos (HeldChart.left_cont L V) nz
  rw [HeldChart.left_center] at k
  exact identity a χ q small P sample L Y
    (intact q ws P sample sq sub margin hd hv one tight hw k) cap late

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.physical
#print axioms XuGap.TreeSlice.physical_derivative
