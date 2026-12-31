# Direct source client for first compound whole-parent affine selector
Source-only (no compiler). The previously accepted actual first owner proof identified the parent selector as a structural potential, not the current coefficient nonzero test. The following is a concrete finite construction for that input of ActualCompoundSelectedRowsWindows432, from actual physical face rows, the actual truncated ell stencil, and the literal actual predictor route table. It does not solve the remaining quantitative support certificates merely by naming this construction.

## 1. Physical finite potential.
Use ActualCompoundSelectedCurvatureJet432.routeStoredLinks and nativeSelectedFaceRoute on (X h).fx p, fμ p,fν p. Convert each actual native stored link to Paper via siteEquiv (N*2) cutFine, keeping stored direction. The union for fine parent p includes its own face plus every face u in the ACTUAL truncated ell row roster, across all three output/input colors (regardless of the instantaneous numerical coefficient). This roster is extracted at cutoff before chart differentiation; do not use {u | ell(p,c)(u,c') ≠ 0} at the held draw.

For noise parent b use the two true MID end-frame tables of Q_s,b, ActualOrderedStationaryFrameTable432.actualFrameAllOrderTestReads for both ends, plus actual connector path table (all candidates, with actual origins), and any other predictor argument route present in the chosen protected original graph. Convert each native MID stored link by siteEquiv N cutN to Paper. For each stored MID link j the two actual fine input links are firstLink N j and secondLink N j. No new midpoint variation. If a connector is inverse-oriented, routeStoredLinks selects the predecessor before conversion; both physical hard links are still present. The finite union includes all frame orders and connector eligibility alternatives, not just minimizer's current nonzero dQ column. Pure discrete guards outside affine *argument* potential still belong to complete owner mandatory support, but not to selection of affine rows. Keep these two roles distinct.

Here is an explicit source-level construction using existing exact APIs. Noise MidReads is the just-described finite physical read table, not an independent chosen support. EllRows is the actual finite stencil before numerical evaluation.

```lean
import ActualCompoundSelectedCurvatureJet432
import ActualOrderedStationaryFrameTable432

noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualInnerUnionReserve851
  XuGap.ActualInnerOwnerRefinement851
  XuGap.ActualOwnerNativeAnchorAffineBind851

variable (N M : ℕ+) (L : ℕ)
local instance : PseudoMetricSpace (NativeSite M.val) := nativeCoarseMetric M.val
variable {F B C K H Seed : Type*}
  [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq F] [DecidableEq C] [Fintype H] [Fintype Seed]

def firstStoredNativeFineToPhysical (cutFine : Paper.Lattice (N*2))
    (e : Link (N*2).val) : FineLink N :=
  (siteEquiv (N*2) cutFine e.1,e.2)

def actualFirstFacePotential (cutFine : Paper.Lattice (N*2))
    (X : H → Input (n:=(N*2).val) (m:=M.val)
      (F:=F) (B:=B) (C:=C) (K:=K)) (h:H) (p:F) : Finset (FineLink N) := by
  classical
  exact ((routeStoredLinks (X h).fx p
      (nativeSelectedFaceRoute (X h).fμ p (X h).fν p)).toFinset).image
        (firstStoredNativeFineToPhysical N cutFine)

def actualFirstFineParentPotential (cutFine : Paper.Lattice (N*2))
    (X : H → Input (n:=(N*2).val) (m:=M.val)
      (F:=F) (B:=B) (C:=C) (K:=K))
    (ellRows : H → F → Finset F) (h:H) (p:F) : Finset (FineLink N) := by
  classical
  exact (insert p (ellRows h p)).biUnion (actualFirstFacePotential N M cutFine X h)

def actualFirstMIDLinkPhysical (cutN : Paper.Lattice N)
    (e : Link N.val) : CoarseLink N := (siteEquiv N cutN e.1,e.2)

def actualFirstNoiseParentPotential (cutN : Paper.Lattice N)
    (midReads : H → B → Finset (Link N.val)) (h:H) (b:B) :
    Finset (FineLink N) := by
  classical
  exact (midReads h b).biUnion fun e =>
    {firstLink N (actualFirstMIDLinkPhysical N cutN e),
     secondLink N (actualFirstMIDLinkPhysical N cutN e)}

def actualFirstFineParentSelected
    (sites : Seed → Finset (NativeSite M.val)) (cutFine : Paper.Lattice (N*2))
    (cutN : Paper.Lattice N) (r:ℝ) (tree:FineLink N→Bool)
    (X : H → Input (n:=(N*2).val) (m:=M.val)
      (F:=F) (B:=B) (C:=C) (K:=K))
    (ellRows : H → F → Finset F) (h:H) : F→Bool :=
  actualCompoundSelectedRow N M L sites cutN r tree
    (actualFirstFineParentPotential N M cutFine X ellRows h)

def actualFirstNoiseParentSelected
    (sites : Seed → Finset (NativeSite M.val)) (cutN : Paper.Lattice N)
    (r:ℝ) (tree:FineLink N→Bool)
    (midReads : H → B → Finset (Link N.val)) (h:H) : B→Bool :=
  actualCompoundSelectedRow N M L sites cutN r tree
    (actualFirstNoiseParentPotential N cutN midReads h)

-- Direct actual parent anchors of firstGeneratedOwnerGeometry:
def actualFirstFineParentAnchor
    (cutFine : Paper.Lattice (N*2)) (cutN : Paper.Lattice N)
    (X : H → Input (n:=(N*2).val) (m:=M.val)
      (F:=F) (B:=B) (C:=C) (K:=K)) (h:H) (p:F) : NativeSite M.val :=
  firstFineAnchor N M L cutN (componentFineFace N M cutFine X h p)

def actualFirstNoiseParentAnchor
    (X : H → Input (n:=(N*2).val) (m:=M.val)
      (F:=F) (B:=B) (C:=C) (K:=K)) (h:H) (b:B) : NativeSite M.val :=
  toNativeSite ((X h).bond b).1
```

## 2. Direct hNoInner for the actual affine row slot (source).
Instantiate original actualCompoundSelectedNoInner twice, separately F/B. Its geometry hypotheses below are literal stencil support, **not** the desired numerical no-inner statement. They must be discharged from actual ell and predictor tables, retaining actual oriented common-coordinate reads. All proof branches use the existing theorem before any value of dF/dQ.

```lean
theorem actualFirstPhysicalAffineNoInner
    (sites : Seed → Finset (NativeSite M.val))
    (cutFine : Paper.Lattice (N*2)) (cutN : Paper.Lattice N)
    (r b0 : ℝ) (hb : 2*r ≤ 10*r-b0)
    (tree : FineLink N→Bool)
    (X : H → Input (n:=(N*2).val) (m:=M.val)
      (F:=F) (B:=B) (C:=C) (K:=K))
    (ellRows : H → F → Finset F)
    (midReads : H → B → Finset (Link N.val))
    (hF : ∀ h p e, e ∈ actualFirstFineParentPotential N M cutFine X ellRows h p →
      dist (actualFirstFineParentAnchor N M L cutFine cutN X h p)
        (compoundNativeParent N M L cutN e.1) ≤ b0)
    (hB : ∀ h q e, e ∈ actualFirstNoiseParentPotential N cutN midReads h q →
      dist (actualFirstNoiseParentAnchor M X h q)
        (compoundNativeParent N M L cutN e.1) ≤ b0)
    (owner : originalFullSeedComponent851 sites r) (h:H)
    (a : InputRow F B)
    (hi : actualInnerUnionMask sites r owner
      (physicalAffineAnchor (actualFirstFineParentAnchor N M L cutFine cutN X h)
        (actualFirstNoiseParentAnchor M X h) a) = true) :
    physicalAffineSelected
      (actualFirstFineParentSelected N M L sites cutFine cutN r tree X ellRows h)
      (actualFirstNoiseParentSelected N M L sites cutN r tree midReads h)
      a = false := by
  cases a with
  | inl p =>
    rcases p with ⟨p,i,c⟩
    exact actualCompoundSelectedNoInner N M L sites cutN r b0 hb tree
      (actualFirstFineParentPotential N M cutFine X ellRows h)
      (actualFirstFineParentAnchor N M L cutFine cutN X h) (hF h)
      owner p hi
  | inr q =>
    rcases q with ⟨q,c⟩
    exact actualCompoundSelectedNoInner N M L sites cutN r b0 hb tree
      (actualFirstNoiseParentPotential N cutN midReads h)
      (actualFirstNoiseParentAnchor M X h) (hB h)
      owner q hi

end Step17Source.Occupied.HardTwo
```

Exact intended source assembly: seed sites = firstGeneratedSeedSites ... h0 flag Sf Sn Bad; affine of firstGeneratedOwnerGeometry = physicalAffineAnchor (actualFirstFineParentAnchor ... h) (actualFirstNoiseParentAnchor ... h); selected = physicalAffineSelected (actualFirstFineParentSelected ... h) (actualFirstNoiseParentSelected ... h). The same two parent selector functions go into compoundSelectedRows as sf/sb. Do not compute another mask from dF/dQ. This is an actual client of hNoInner and not just another general metric triangle theorem.

## 3. Remaining genuine leaves and scale proof.
Fine potential: actual truncated ell row footprint before chart, each coefficient reads actual faces within the original cutoff separation, plus one fine face edge. Project through hardMidParent and centered ordinary parent. Noise potential: actual both endpoint fixed-window frame reads, full preliminary/pair orders, root connector routes, true physical hard lifting. Original stationary frame implicit solution's support follows from objective input constancy outside complete actual route union and actual protected uniqueness (see actualFrameYInputReads, actualFrameInputDerivativeOutside, and Cold2 implicit predictor source). Exact left strike coordinate transported by signed orientation map when needed. A potential member places its start within the fixed affine radius b0 ≤ r/10 by the original truncation/delay (projected fine displacement ≤ r/50 plus fixed grid stencils; actual finite fixed-L order and hard factor included). With r≥0 and b0≤r/10, hb follows immediately. hF/hB must be proved for the actual instantiated ell and noise lifts; no use of selection/repaired references to assert these metric bounds. Distinct mandatory H300 tests, inverse window cross rows, negative read support still retained in the owner component (up to H342), even though not all are affine argument dependencies.

Potential geometry alone doesn't prove the other hNum terms: actual inner raw corollary/annular Taylor loss and true normalized determinant/ratio likelihood price are separate in prior Step22 same-X owner note. This source doesn't assert source-only Lean has replayed.


## 4. Concrete modular metric supplier from the actual two-level parent.
Existing OriginalActualGeneratedSeedGeometry851.nativeCenteredParentVal is floor((coord+(L−1)/2)/L) modulo M, and nativeCoarseMetric.dist is nativeSupDist, defined by the least coordinate sup-radius of an integer lifted torus shift. Original ActualKernelReindex siteEquiv subtracts fixed cutN+1 in the inverse. Let cμ be the chosen integer representative of cutNμ, zμ any integer lift of the PHYSICAL fine site. Then its actual compound parent modulo M is

    floor((floor((zμ−1)/2) − cμ − 1 + floor((L−1)/2))/L)
    = floor((zμ − 1 + 2(−cμ−1+floor((L−1)/2)))/(2L)).

This uses N=LM exactly. Changing z by 2N changes inner hard parent by N, outer by M; changing the cut representative c by N likewise changes outer by −M. Thus equality holds even wrapped, not merely in a nonwrapping interior patch. For a physical lifted displacement d between two stored fine starts, choose the above quotient difference as a genuine integer coarse torus shift. Integer floor inequality gives its coordinate magnitude at most ceil(|dμ|/(2L)); in particular native coarse dist ≤ ||d||∞/(2L)+1. This is stronger than separately estimating hard parent jump and ordinary parent jump; it is not false Lipschitz at a boundary.

For actual numerical fine curvature parent p and u in its retained ell stencil, original primary §10.2 truncates every ell factor at complete lifted path length floor(r/10^5) in fine units, counting BOTH endpoint shifts/connecting root paths and multiplying coarse lengths by L before truncating; at most eight factors in full six-row compound physical expressions, not eight independent long terms per selected row. The hard factor is fixed and its complete bounded residue hull adds C_L coarse units (if truncation applied on MID instead, hard expansion doubles the retained length). Thus actual FineCol potential link start admits physical displacement bound 16 r/10^5 + C_L in fine units from the physical start of p (factor 16 conservatively covers eight factors and hard expansion). This includes own four face stored paths, orientation shifts, and all actual ell indexed faces. The exact compound estimate is b0 ≤ 16r/(10^5·2L)+C'_L. No support of current numerical ell needed. For ordinary predictor end windows and root connector, §7.1 actual patches use fixed J-dependent windows in MID and corresponding coarse root cell (including bond's other endpoint within one output unit). All 24 order candidates travel within the fixed lifted rectangular box; any inverse path uses predecessor, and hard two physical expansion increases the MID lifted bound by factor 2 plus one. Thus from the physical anchor coarse root's actual MID center and any candidate predictor argument fine start, displacement ≤ C''_L, uniformly in coupling r on fixed-L first stage. The underlying fine anchor chosen at true Paper.fineSite of that physical MID center has exact compound parent equal to the bond source coarse anchor by compound_parent_at_mid and centered integer cell identity. If a predictor table includes the longer original allowed complete truncated root path, its bound is again ≤16r/10^5+C''_L. This explicitly uses actual X.bond source coordinates and cut alignment; one must not set cutN independent of the registered native output alignment.

Choose r sufficiently large AFTER fixed L,J (the original b and r delays): C'_L+C''_L+1 ≤ r/100. Both parent potentials then satisfy b0=r/10 with ample room. The original §10.2 numerical row r/50 bound is stronger in its own complete geometry; the above direct parent arithmetic explains why same bound may be weakened safely to r/10 for hNoInner. Therefore the mathematical hF/hB are proved on literal actual retained stencil tables. For native replay still missing the exact typed route-length/lift certificate from those actual tables and integer floor inequality proof; one must not promote this arithmetic to a compiled native hF/hB. The literal candidate frame route table APIs already provide the finite read sets and same-lift endpoint proof; connector and ell table physical registration remains source-only at this time.

## 5. Minimal arithmetic source leaf for native replay (not run).
This uses the actual floor expression above. Exact Lean 4.32 Init.Data.Int.DivMod.Lemmas contains Int.mul_add_ediv_right, Int.ediv_ediv_of_nonneg, Int.ediv_mul_le, Int.lt_ediv_add_one_mul_self with the shown signatures. These two declarations can be replayed independent of heavy Paper imports. They do not alone imply the modular torus source without the actual alignment and lift certificates.

```lean
import Mathlib

lemma actualCompoundFloor (z a L : ℤ) :
    (z / 2 + a) / L = (z + 2*a) / (2*L) := by
  have h : (z + 2*a) / 2 = z / 2 + a := by
    calc
      _ = (a*2+z) / 2 := by congr 1 <;> ring
      _ = a + z/2 := Int.mul_add_ediv_right a z (by decide)
      _ = _ := add_comm _ _
  calc
    _ = (z + 2*a) / 2 / L := by rw [h]
    _ = _ := Int.ediv_ediv_of_nonneg (by decide : 0 ≤ (2:ℤ))

lemma actualFloorDisplacement (x y B : ℤ) (hB : 0 < B) :
    |y/B - x/B| * B ≤ |y-x| + B - 1 := by
  have hx0 := Int.ediv_mul_le x (ne_of_gt hB)
  have hx1 := Int.lt_ediv_add_one_mul_self x hB
  have hy0 := Int.ediv_mul_le y (ne_of_gt hB)
  have hy1 := Int.lt_ediv_add_one_mul_self y hB
  have hd0 := le_abs_self (y-x)
  have hd1 := neg_abs_le (y-x)
  rw [← abs_of_pos hB, ← abs_mul]
  -- Avoid rewriting B on the right when converting only the left product;
  -- if rw rewrites its RHS occurrence, use calc below instead.
  apply abs_le.mpr
  constructor <;> nlinarith only [hx0,hx1,hy0,hy1,hd0,hd1]
```

Preferred robust second proof tail, replacing the rw/apply portion above:

```lean
  calc
    |y/B-x/B| * B = |(y/B-x/B)*B| := by rw [abs_mul, abs_of_pos hB]
    _ ≤ |y-x|+B-1 := by
      apply abs_le.mpr
      have hx1' : x ≤ (x/B+1)*B-1 := by omega
      have hy1' : y ≤ (y/B+1)*B-1 := by omega
      constructor <;> nlinarith only [hx0,hx1',hy0,hy1',hd0,hd1]
```
The integer strict bounds must be weakened to \(\le -1\), as done in robust tail, to obtain the sharpened B−1 rather than B. For the actual b0 radius even the weaker B bound suffices.
