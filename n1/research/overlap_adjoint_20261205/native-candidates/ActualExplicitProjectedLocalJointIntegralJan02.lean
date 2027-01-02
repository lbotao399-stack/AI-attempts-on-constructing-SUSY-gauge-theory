import ActualExplicitProjectedNumericLocalTermJan02
import ActualOldReverseLocalOwnerScalarPrice432
import B7ActualOldComponentExplicitUsedMarginal432

/-! Exact same original local selected Gaussian/owner/ratio weight
consumes the reconstructed local assigned coefficient. Positive
rare event grouping enters its existing base slot, not a second
measure or separately normalized role. Source-only. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 NativeSchwartz
  ActualSelectedEnergyRoster851 ActualSeedOwnerCardinality851
  ActualInnerUnionReserve851 MeasureTheory
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators ENNReal Matrix
noncomputable section
variable {N:ℕ+}{I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (Held:ActualOrdinaryHeldPhysicalCoordinates N I RR)
local notation "ι"=>Held.used
variable {Y Seed F B C K A H Fr De Tag Pr γ:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C][DecidableEq Fr]
 [Fintype γ]
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))
local instance : DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
-- true member-key projected owner/ratio/local optional roster
variable (Owners:Finset (originalFullSeedComponent851 G.sites G.r))
variable (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(ordinaryBase score:(ι→ℝ)→ℂ)
-- assigned = actualExplicitProjectedLocalAssignedReadJan02 of the
-- exact projected local trace, mass = exact finite rare event group T.
variable (assigned:(ι→ℝ)→ℂ)(mass:(ι→ℝ)→ℝ)

def actualExplicitProjectedBaseWithRareJan02(z:ι→ℝ):ℂ:=
  ordinaryBase z*assigned z*(mass z:ℂ)

/-- Literal multiplication of actual signed assigned read and grouped
rare mass into the one original owner/ratio/optional scalar weight.
No separate current measure or copied scalar divisor. -/
theorem actualExplicitProjectedOwnerWeightFactorJan02(z:ι→ℝ):
    assigned z*(mass z:ℂ)*actualOldReverseLocalOwnerScalarWeight432 G V Owners β ratio ordinaryBase score z=
      actualOldReverseLocalOwnerScalarWeight432 G V Owners β ratio
        (actualExplicitProjectedBaseWithRareJan02 ordinaryBase assigned mass) score z:=by
  unfold actualOldReverseLocalOwnerScalarWeight432 actualExplicitProjectedBaseWithRareJan02
  ring

/-- Exact one normalized marginal integral on original Used and
physical y, beta. Owner/ratio price receiver already controls the
absolute integral of this SAME density times weight. -/
def actualExplicitProjectedLocalJointIntegralJan02:ℂ:=
  ∫z:ι→ℝ,actualOldReverseLocalOwnerScalarWeight432 G V Owners β ratio
      (actualExplicitProjectedBaseWithRareJan02 ordinaryBase assigned mass) score z *
      actualComplexDensity (actualHeldLocalPrecision Held.w Held.rows Held.used Held.y) β z

theorem actualExplicitProjectedBaseBoundJan02(L B0:ℝ)(hL:0≤L)(hB:0≤B0)
    (hAssigned:∀z,‖assigned z‖≤L)(hOrd:∀z,‖ordinaryBase z‖≤B0)
    (hmass:∀z,0≤mass z∧mass z≤1)(z:ι→ℝ):
    ‖actualExplicitProjectedBaseWithRareJan02 ordinaryBase assigned mass z‖≤B0*L:=by
  simp only [actualExplicitProjectedBaseWithRareJan02,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hmass z).1]
  calc
    _≤(B0*L)*1:=mul_le_mul (mul_le_mul (hOrd z) (hAssigned z) (norm_nonneg _) hB)
      (hmass z).2 (hmass z).1 (mul_nonneg hB hL)
    _=_:=mul_one _

/-- The actual original local scalar price theorem's hrare input,
from the exact positive event set mass on distinct physical links.
The e injection must be the actual complete three-color Used link
coordinates, not independently chosen sample positions. -/
theorem actualExplicitProjectedBaseRareSupportJan02 {κ χ:Type}[Fintype χ]
    (e:κ×χ↪ι)(R:ℝ)
    (hmass:∀z,¬(∀j:κ,R^2≤∑a:χ,(z(e(j,a)))^2)→mass z=0)
    (z:ι→ℝ)(h:¬(∀j:κ,R^2≤∑a:χ,(z(e(j,a)))^2)):
    actualExplicitProjectedBaseWithRareJan02 ordinaryBase assigned mass z=0:=by
  simp [actualExplicitProjectedBaseWithRareJan02,hmass z h]

end
end XuGap.ActualGeneratedComponentIntegrated851
