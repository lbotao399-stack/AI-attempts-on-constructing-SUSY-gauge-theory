import ActualCompoundSelectedRowsWindows432
import OriginalActualSelectedCovarianceDerived851

/-! Exact global original first covariance receiver on literal
compound full midpoint roster, not an arbitrary window. True
selected positive floor, actual weighted inverse row/col and
physical exterior margin determine native defect/covariance.
Source-only, physical cap proofs and replay separate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedCovarianceDerived851 XuGap.ActualPhysicalWindowDecay851
  XuGap.ActualPrincipalPathPower851 XuGap.ActualRowColQuadratic851 Matrix
open scoped BigOperators Matrix
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]

/-- Original d_L: true projected initial endpoint on compound
raw fine physical column, including every color. -/
def actualFirstCompoundColumnDist432 (i j:FineCol N):ℝ:=
  dist (compoundNativeParent N M L cutN i.1.1)
       (compoundNativeParent N M L cutN j.1.1)

theorem actualFirstGlobalCovarianceFromWeighted432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:FineLink N→Bool)(radius:ℕ)
    (A:Rows (FineCol N) R)(m M0 K ρ D BA BR y:ℝ)
    (hm:0<m)(hM:m<M0)(hK:0≤K)(hρ:0≤ρ)(hBA:0≤BA)(hBR:0≤BR)(hy:0<y)
    (hMargin:∀i j:FineCol N,j∉(compoundFullWindowRoster N radius).patch i→
      D≤actualFirstCompoundColumnDist432 N M L cutN j i)
    (hL:(fullSelectedGram (compoundWindows N M L sites cutN r tree radius) A-
      m•(1:Matrix (FineCol N) (FineCol N) ℝ)).PosSemidef)
    (hU:(M0•(1:Matrix (FineCol N) (FineCol N) ℝ)-
      fullSelectedGram (compoundWindows N M L sites cutN r tree radius) A).PosSemidef)
    (hR:rowCap (fullSelectedGram (compoundWindows N M L sites cutN r tree radius) A)⁻¹ K)
    (hC:colCap (fullSelectedGram (compoundWindows N M L sites cutN r tree radius) A)⁻¹ K)
    (haR:∀i,∑j,weightAbs (actualFirstCompoundColumnDist432 N M L cutN) (2*ρ)
      (fullSelectedGram (compoundWindows N M L sites cutN r tree radius) A) i j≤BA)
    (haC:∀j,∑i,weightAbs (actualFirstCompoundColumnDist432 N M L cutN) (2*ρ)
      (fullSelectedGram (compoundWindows N M L sites cutN r tree radius) A) i j≤BA)
    (hrR:∀i,∑j,weightAbs (actualFirstCompoundColumnDist432 N M L cutN) (2*ρ)
      (actualRtilde (fullSelectedGram (compoundWindows N M L sites cutN r tree radius) A)
        (compoundFullWindowRoster N radius) 0) i j≤BR)
    (hrC:∀j,∑i,weightAbs (actualFirstCompoundColumnDist432 N M L cutN) (2*ρ)
      (actualRtilde (fullSelectedGram (compoundWindows N M L sites cutN r tree radius) A)
        (compoundFullWindowRoster N radius) 0) i j≤BR)
    (hSmall:K*(Real.exp (-ρ*D)*(BA*BR))≤1/(2*M0)):
    let w:=compoundWindows N M L sites cutN r tree radius
    let C:=w.cov A
    let Q:=y⁻¹•C⁻¹
    C.PosDef ∧ Q.PosDef ∧ (y•Q)*C=1 ∧
      ((K+K*(Real.exp (-ρ*D)*(BA*BR)))•
        (1:Matrix (ActiveCol N M L sites cutN r tree) (ActiveCol N M L sites cutN r tree) ℝ)-C).PosSemidef:=by
  classical
  let w:=compoundWindows N M L sites cutN r tree radius
  let G:=fullSelectedGram w A
  let O:=compoundFullWindowRoster N radius
  let d:=actualFirstCompoundColumnDist432 N M L cutN
  let ε:=Real.exp (-ρ*D)*(BA*BR)
  have hG:G.PosDef:=actualPositiveFromFloor G m hm hL
  have htri:∀i j k,d i j≤d i k+d k j:=by
    intro i j k
    exact dist_triangle _ _ _
  have hnon:∀i j,0≤d i j:=fun _ _=>dist_nonneg
  have hdef:=actualWeightedResidualRowCol G hG O 0 (by norm_num)
    d ρ D BA BR hρ hBA hBR htri hMargin
    (by simpa [G,d,w] using haR) (by simpa [G,d,w] using haC) hrR hrC
  have hdefRC:=actualWeightedToRowCol (actualDefect G O 0) d ρ ε hρ hnon hdef.1 hdef.2
  exact actualOriginalCovarianceDerived w A O
    (compoundWindowRoster_match N M L sites cutN r tree radius)
    m M0 K ε y hm hM hK (by dsimp [ε]; positivity) hy hL hU hR hC
      hdefRC.1 hdefRC.2 hSmall

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstGlobalCovarianceFromWeighted432
