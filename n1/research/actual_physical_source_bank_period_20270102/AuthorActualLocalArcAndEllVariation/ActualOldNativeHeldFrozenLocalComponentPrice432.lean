import ActualOldNativeFrozenPlateauComponentPrice432
import ActualOldNativeHeldFrozenPlateauRead432
import ActualOldNativeFrozenPlateauPhysicalExp432
import ActualOldNativeHeldTreeOneUnified432
import ActualOldNativeSameDirectionInsertionAdd432
/-! Actual held completion, including true frozen values. The
sum of the actual held active coordinates and the literal frozen
profile reconstructs the original held physical field on each
protected read at which Eq(10.6) has placed the frozen relative
log in its true plateau. No arbitrary projection of UF. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]

/-- Actual local affine direction price. The broad owner profile
pays the original real active coordinate (not its compact image);
the protected frozen relative-copy plateau pays its literal
small logarithm. Active/frozen disjoint, so a maximum suffices. -/
theorem actualOldNativeHeldFrozenLocalComponentPrice432
    (L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (A:Rows (Link N.val×Fin 3) R)(V:Config M.val)(UF:Config N.val)(g:ℝ)
    (z:ActualOldOrdinaryActiveCol432 N M L sites r tree→ℝ)
    (dchart cfrozen t Crel cchart:ℝ)(χ:ℝ→ℝ)
    (hd:dchart≤1)(ht:0<t)(hf:0<cfrozen)(hcchart:0≤cchart)
    (hChart:Crel*t<dchart)(hscale:(Real.pi/2)*Crel≤cfrozen)
    (hχ:∀x:ℝ,0≤x→x≤1→χ x=1)
    (e:Link N.val)(c:Fin 3)
    (hActive:|actualHeldCoordinate (actualOldOrdinaryNativeWindows432 N M L sites r tree) A g z (e,c)|≤2*cchart*t)
    (hRel:actualFrozenLink sites L r tree e=true→
      chord (UF e*((centeredReplica (n:=N.val) L V) e)⁻¹)≤Crel*t):
    |actualHeldCoordinate (actualOldOrdinaryNativeWindows432 N M L sites r tree) A g z (e,c)+
      actualOldNativeCanonicalFrozenVec432 L sites r tree V UF dchart cfrozen t χ (e,c)|≤
        max (2*cchart) cfrozen*t:=by
  by_cases he:actualFrozenLink sites L r tree e=true
  · rw [actualOldNativeCanonicalFrozenHeldCoordinateZero432 L sites r tree A g z e c he,zero_add]
    simp only [actualOldNativeCanonicalFrozenVec432,he,if_true,actualOldNativeFrozenRawLogVec432]
    have hsmall:(Real.pi/2)*chord (UF e*((centeredReplica (n:=N.val) L V) e)⁻¹)≤cfrozen*t:=by
      have h:=mul_le_mul_of_nonneg_left (hRel he) (by positivity:0≤Real.pi/2)
      calc
        _≤(Real.pi/2)*(Crel*t):=h
        _=((Real.pi/2)*Crel)*t:=by ring
        _≤cfrozen*t:=mul_le_mul_of_nonneg_right hscale ht.le
    exact (actualOldNativeFrozenPlateauComponentPrice432 _ dchart cfrozen t χ hd
      (mul_pos hf ht) ((hRel he).trans_lt hChart) hsmall hχ c).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le)
  · simp only [actualOldNativeCanonicalFrozenVec432,he,Bool.false_eq_true,if_false,add_zero]
    exact hActive.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldFrozenLocalComponentPrice432
