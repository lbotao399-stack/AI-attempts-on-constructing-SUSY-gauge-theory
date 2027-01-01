import ActualOldSharpFinalKComplexCompleteRead432
import OriginalActualGeneratedAffineMask851

/-! True original selected physical seed face has every
stored link in tree or frozen mask. This follows from
the actual generated seed incident list, not a sample
of the Gaussian field. Literal original ordinary
centered parent only. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

theorem actualOldSharpFaceStoredBaseCorner432(p:OldPlaquetteIndex n)(e:Link n)
    (he:e∈actualOldPlaquetteRead p):
    e.1∈actualOldPlaquetteCorners432 p:=by
  rcases p with ⟨x,ρ,σ⟩
  simp [actualOldPlaquetteRead] at he
  rcases he with rfl|rfl|rfl|rfl <;> simp [actualOldPlaquetteCorners432]

/-- All true projected corners of a physical original fine
seed are actual generated incident sites. The native mask
sees at least the stored base endpoint at distance zero.
No additional physical site, tag or tree is created. -/
theorem actualOldSharpSeedFaceInactive432 {Seed:Type}
    (sites:Seed→Finset (NativeSite m))(L:ℕ)(r:ℝ)(hr:0≤r)
    (tree:Link n→Bool)(p:OldPlaquetteIndex n)(s:Seed)
    (hSeed:∀x∈actualOldPlaquetteCorners432 p,
      nativeCenteredParent (m:=m) L x∈sites s)
    (e:Link n)(he:e∈actualOldPlaquetteRead p):
    actualActiveLink sites L r tree e=false:=by
  have hy:=hSeed e.1 (actualOldSharpFaceStoredBaseCorner432 p e he)
  by_contra hn
  have ht:actualActiveLink sites L r tree e=true:=by simpa using hn
  have hfar:=
    (actualActiveEndpointsFar sites L r tree e ht s
      (nativeCenteredParent (m:=m) L e.1) hy).1
  rw [dist_self] at hfar
  linarith

theorem actualOldSharpSeedFaceNonTreeFrozen432 {Seed:Type}
    (sites:Seed→Finset (NativeSite m))(L:ℕ)(r:ℝ)(hr:0≤r)
    (tree:Link n→Bool)(p:OldPlaquetteIndex n)(s:Seed)
    (hSeed:∀x∈actualOldPlaquetteCorners432 p,
      nativeCenteredParent (m:=m) L x∈sites s)
    (e:Link n)(he:e∈actualOldPlaquetteRead p)(ht:tree e=false):
    actualFrozenLink sites L r tree e=true:=by
  have hi:=actualOldSharpSeedFaceInactive432 sites L r hr tree p s hSeed e he
  simpa [actualActiveLink,ht] using hi

/-- Actual adjacent physical read agrees when every tree
and every frozen link agrees. The actual selected seed
face therefore sees a fixed chord before the active
Gaussian variables are integrated. -/
theorem actualOldSharpSeedFaceReadEq432 {Seed:Type}
    (sites:Seed→Finset (NativeSite m))(L:ℕ)(r:ℝ)(hr:0≤r)
    (tree:Link n→Bool)(p:OldPlaquetteIndex n)(s:Seed)
    (hSeed:∀x∈actualOldPlaquetteCorners432 p,
      nativeCenteredParent (m:=m) L x∈sites s)
    (U V:Config n)
    (hTree:∀e,tree e=true→U e=V e)
    (hFrozen:∀e,actualFrozenLink sites L r tree e=true→U e=V e):
    plaquette U p.1 p.2.1 p.2.2=plaquette V p.1 p.2.1 p.2.2:=by
  apply actualOldPlaquetteReadEq432
  intro e he
  cases ht:tree e with
  | false=>exact hFrozen e (actualOldSharpSeedFaceNonTreeFrozen432 sites L r hr tree p s hSeed e he ht)
  | true=>exact hTree e ht

section Generated
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualChosenSeedSector851
variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]
variable (X:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))

/-- Bind the preceding geometric source to the literal
actual typed selected fine seed from Sf, in the SAME
generated sector as the frozen mask. -/
theorem actualOldSharpChosenFineSeedHeld432
    (L:ℕ)(r:ℝ)(hr:0≤r)(flag:Flag→NativeSite m)
    (Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)(tree:Link n→Bool)
    (a:F)(ha:a∈Sf)(e:Link n)
    (he:e∈actualOldPlaquetteRead (X.fx a,X.fμ a,X.fν a)):
    actualActiveLink (generatedSeedSites X L flag Sf Sn Bad) L r tree e=false:=by
  let s:actualChosenSeeds Sf Sn Bad:=⟨.inl a,by simp [actualChosenSeeds,ha]⟩
  apply actualOldSharpSeedFaceInactive432
    (generatedSeedSites X L flag Sf Sn Bad) L r hr tree
    (X.fx a,X.fμ a,X.fν a) s _ e he
  intro x hx
  simp [actualOldPlaquetteCorners432] at hx
  rcases hx with rfl|rfl|rfl|rfl <;>
    simp [s,generatedSeedSites,physicalFineIncident]

end Generated

end
end Step17Source.Occupied.Marked
