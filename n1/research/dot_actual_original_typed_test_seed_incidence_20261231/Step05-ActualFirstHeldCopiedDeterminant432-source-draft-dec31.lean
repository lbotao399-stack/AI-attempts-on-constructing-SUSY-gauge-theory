import Step05ActualFirstHeldMandatoryValues432

/-! Concrete held first determinant input constructor. The copied X,
copied dF/dQ, fixed physical frozen logarithm and structural potentials
are functions of the original chosen chart, not current Z. Reference
is the literal same-tag empty seed row bank. No independently fitted
mean and no log of a zero Haar factor. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
variable (N M:ℕ+)
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "X" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed Z:Type}[Fintype Seed]

def actualFirstHeldCopiedDeterminant432
    (sites:Seed→Finset (NativeSite M.val))(cutN:Paper.Lattice N)
    (r:ℝ)(radius:ℕ)(tree:FineLink N→Bool)
    (frozen:FineCol N→ℝ)(copyX:H→X)
    (dF:H→F→Fin 3→FineCol N→ℝ)(dQ:H→B→Fin 3→FineCol N→ℝ)
    (potentialF:H→F→Finset (FineLink N))(potentialB:H→B→Finset (FineLink N))
    (Xhat:H→X)(dF0:H→F→Fin 3→FineCol N→ℝ)(dQ0:H→B→Fin 3→FineCol N→ℝ)
    (potentialF0:H→F→Finset (FineLink N))(potentialB0:H→B→Finset (FineLink N)):
    ActualFirstHeldDeterminantInputs432 N M (Seed:=Seed)(H:=H)(Z:=Z) where
  sites:=sites
  cutN:=cutN
  r:=r
  radius:=radius
  tree:=tree
  rawFrozen _:=frozen
  X _:=copyX
  w _:=1/384
  dF _:=dF
  dQ _:=dQ
  potentialF:=potentialF
  potentialB:=potentialB
  Xhat:=Xhat
  dF0:=dF0
  dQ0:=dQ0
  potentialF0:=potentialF0
  potentialB0:=potentialB0

end Step17Source.Occupied.HardTwo
