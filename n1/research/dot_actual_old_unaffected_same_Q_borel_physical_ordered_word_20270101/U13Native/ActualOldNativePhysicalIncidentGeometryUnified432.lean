import OriginalActualNativeCenteredSiteCore851
import OriginalActualPhysicalRowInputCore851

/-! Dependency-safe exact suffix of OriginalActualGeneratedSeedGeometry851.
The already imported native centered site core supplies NativeSite,
toNativeSite, and nativeCenteredParent. The definitions below are
the literal original two physical incident-site functions, with
identical bodies and names; do not coimport the full original seed
geometry module with duplicate native centered declarations. -/
namespace XuGap.ActualGeneratedSeedGeometry851
open ActualPhysicalRowPriceBinding851 ActualFiniteSU2OverlapU01
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def physicalFineIncident (L:ℕ)(p:F):Finset (NativeSite m):=
  {nativeCenteredParent L (X.fx p),nativeCenteredParent L (advance (X.fx p) (X.fμ p)),
   nativeCenteredParent L (advance (X.fx p) (X.fν p)),nativeCenteredParent L (advance (advance (X.fx p) (X.fμ p)) (X.fν p))}

def physicalNoiseIncident (b:B):Finset (NativeSite m):=
  {toNativeSite (X.bond b).1,toNativeSite (advance (X.bond b).1 (X.bond b).2)}

end
end XuGap.ActualGeneratedSeedGeometry851
#print axioms XuGap.ActualGeneratedSeedGeometry851.physicalFineIncident
#print axioms XuGap.ActualGeneratedSeedGeometry851.physicalNoiseIncident
