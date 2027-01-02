import ActualIntrinsicLocalRemoteReplayJan02
import OriginalShortFullIncidentMandatoryFrozenOwner851

/-! Original actual affine mask on a component, unchanged by
deleting outside nonjoining selected seeds. This directly pays
negative active/frozen/selected-row queries on links with both
physical parent endpoints in the complete projected support.
No equality of ambient seed population or unrelated masks. -/
namespace XuGap.ActualGeneratedAffineMask851
open XuGap XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {S T:Type}[Fintype S][Fintype T]
variable (global:S→Finset (NativeSite m))(loc:T→Finset (NativeSite m))
variable (inc:T↪S)(hgeom:∀t,global (inc t)=loc t)
variable (X:Finset (NativeSite m))(L:ℕ)(r:ℝ)(hr:0≤r)
variable (hOut:∀s,s∉Set.range inc→Disjoint X (originalFullSeedHalo851 global r s))
variable (tree:Link n→Bool)
local notation "p"=>nativeCenteredParent (m:=m) L

/-- A global selected seed within the actual frozen radius
of a true component parent endpoint is itself in the kept
seed population; otherwise its literal H500 overlaps X. -/
theorem actualLocalFrozenHitRetainedJan02(x:NativeSite m)(hx:x∈X)(s:S)(y:NativeSite m)
    (hy:y∈global s)(hd:dist x y≤10*r):s∈Set.range inc:=by
  by_contra hn
  have hh:x∈originalFullSeedHalo851 global r s:=by
    unfold originalFullSeedHalo851
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,by linarith⟩
  exact Finset.disjoint_left.mp (hOut s hn) hx hh

/-- Exact actual original frozen Bool equality, including
tree branch, actual 10r tests and both parent endpoints. -/
theorem actualLocalFrozenNoOutsideReplayJan02(e:Link n)
    (h0:p e.1∈X)(h1:p (advance e.1 e.2)∈X):
    actualFrozenLink global L r tree e=actualFrozenLink loc L r tree e:=by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [actualFrozenLink,decide_eq_true_eq]
  constructor
  · rintro ⟨ht,s,y,hy,hd⟩
    have hs:s∈Set.range inc:=by
      rcases hd with hd|hd
      · exact actualLocalFrozenHitRetainedJan02 global inc X r hr hOut (p e.1) h0 s y hy hd
      · exact actualLocalFrozenHitRetainedJan02 global inc X r hr hOut (p (advance e.1 e.2)) h1 s y hy hd
    obtain ⟨t,rfl⟩:=hs
    exact ⟨ht,t,y,(hgeom t) ▸ hy,hd⟩
  · rintro ⟨ht,t,y,hy,hd⟩
    exact ⟨ht,inc t,y,(hgeom t).symm ▸ hy,hd⟩

theorem actualLocalActiveNoOutsideReplayJan02(e:Link n)
    (h0:p e.1∈X)(h1:p (advance e.1 e.2)∈X):
    actualActiveLink global L r tree e=actualActiveLink loc L r tree e:=by
  unfold actualActiveLink
  rw [actualLocalFrozenNoOutsideReplayJan02 global loc inc hgeom X L r hr hOut tree e h0 h1]

theorem actualLocalSelectedRowNoOutsideReplayJan02
    {Row:Type}(potential:Row→Finset (Link n))(q:Row)
    (hRead:∀e∈potential q,p e.1∈X∧p (advance e.1 e.2)∈X):
    actualGeneratedSelectedRow global L r tree potential q=
      actualGeneratedSelectedRow loc L r tree potential q:=by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [actualGeneratedSelectedRow,decide_eq_true_eq]
  constructor
  · rintro ⟨e,he,ha⟩
    exact ⟨e,he,(actualLocalActiveNoOutsideReplayJan02 global loc inc hgeom X L r hr hOut tree e
      (hRead e he).1 (hRead e he).2) ▸ ha⟩
  · rintro ⟨e,he,ha⟩
    exact ⟨e,he,(actualLocalActiveNoOutsideReplayJan02 global loc inc hgeom X L r hr hOut tree e
      (hRead e he).1 (hRead e he).2).symm ▸ ha⟩
end
end XuGap.ActualGeneratedAffineMask851
