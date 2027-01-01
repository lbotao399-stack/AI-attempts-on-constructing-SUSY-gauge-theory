import B7ActualOldBarePhysicalAPEntire432
import B7ActualOldOriginalDiskFromBareEntire432
import SlopeSelection.Magnetic

/-! Literal original same CouplingFamily real A/P bare matches using
original ZA_eq, actual denominator real and magnetic vacuum real.
Target import source-only. -/
noncomputable section
open LatticeGap LatticeDag LatticeDag.Energy
namespace B7ActualOldBarePartition
variable (fam:CouplingFamily)

def actualBareFamilyA (i N:ℕ)(z:ℂ):ℂ:=
  bareEntireA (n:=(fam.tr fam.lo).size i N) z

def actualBareFamilyP (i N:ℕ)(z:ℂ):ℂ:=
  bareEntireP (n:=(fam.tr fam.lo).size i N) z

theorem denom_size_eq {n m:ℕ}[NeZero n][NeZero m](h:n=m)(β:ℝ):
    XuGap.ActualFiniteSU2OverlapU01.denominator (n:=n) β 0=
      XuGap.ActualFiniteSU2OverlapU01.denominator (n:=m) β 0:=by subst h;rfl

theorem actualBareFamilyA_real (i N:ℕ)(δ:ℝ):
    actualBareFamilyA fam i N ((fam.tr δ).β i N:ℂ)=(ZA fam δ i N:ℂ):=by
  unfold actualBareFamilyA
  rw [bareEntireA_real,denom_size_eq (size_common fam fam.lo δ i N)]
  have h := XuGap.actualU2_original_denominator_real
    ⟨(fam.tr δ).lattice i N,1,one_pos,(fam.tr δ).β i N,(fam.tr δ).β_nonneg i N⟩
  apply Complex.ext
  · simpa using (ZA_eq fam δ i N).2.symm
  · simpa using h

theorem actualBareFamilyP_real (i N:ℕ)(δ:ℝ):
    actualBareFamilyP fam i N ((fam.tr δ).β i N:ℂ)=(ZP fam δ i N:ℂ):=by
  unfold actualBareFamilyP
  rw [bareEntireP_real,SlopeSelection.magnetic_congr (size_common fam fam.lo δ i N)]
  apply Complex.ext
  · rfl
  · simpa using LatticeDag.Xi.vacuum_real (n:=(fam.tr δ).size i N) ((fam.tr δ).β i N)

end B7ActualOldBarePartition
