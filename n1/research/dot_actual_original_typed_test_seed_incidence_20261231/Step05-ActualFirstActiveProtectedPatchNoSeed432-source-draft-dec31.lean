import ActualCompoundAffineMaskAndAnnular432

/-! Literal original chosen active hard-fine link is >10r from all
actual typed seed sites. Every fixed genuine gap/predictor
patch within its declared reach is therefore away from those
same seeds. The actual output flag consistency receipt must
include every corner/base of every actual bad coarse plaquette. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
variable (N M:ℕ+) (L:ℕ)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]

theorem actualFirstActivePatchSeedFree432
    (sites:Seed→Finset (NativeSite M.val))(cutN:Paper.Lattice N)
    (r D:ℝ)(hD:D<10*r)(tree:FineLink N→Bool)(e:FineLink N)
    (he:actualCompoundActiveLink N M L sites cutN r tree e=true)
    (x:NativeSite M.val)
    (hx:dist (compoundNativeParent N M L cutN e.1) x≤D):
    ∀s:Seed,x∉sites s:=by
  intro s hs
  have hf:=actualCompoundActiveFar N M L sites cutN r tree e he s x hs
  linarith

/-- Any actual Bad site would be contained in the true original
seed-site roster by the inspected-output consistency receipt. -/
theorem actualFirstActivePatchNoBad432
    (sites:Seed→Finset (NativeSite M.val))(cutN:Paper.Lattice N)
    (r D:ℝ)(hD:D<10*r)(tree:FineLink N→Bool)(e:FineLink N)
    (he:actualCompoundActiveLink N M L sites cutN r tree e=true)
    (Bad:Finset (NativeSite M.val))
    (hBad:∀x∈Bad,∃s:Seed,x∈sites s)
    (x:NativeSite M.val)
    (hx:dist (compoundNativeParent N M L cutN e.1) x≤D):
    x∉Bad:=by
  intro hb
  obtain ⟨s,hs⟩:=hBad x hb
  exact actualFirstActivePatchSeedFree432 N M L sites cutN r D hD tree e he x hx s hs

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstActivePatchNoBad432
