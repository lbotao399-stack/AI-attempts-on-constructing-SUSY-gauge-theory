import ActualOriginalE2StartupNormalizedHit
import ActualNativeCollarCompensatedStartup
import OriginalActualFlaggedCorrectionOwner851
import OriginalActualGeneratedSeedGeometry851

/-! The actual original normalized positive-plaquette E/K collar
insertion. Actual true flag sites and their complete halos determine
the one real restored owner. The Wilson and collar terms are two
physical derivative summands; the latter is a replacement of one
existing scalar, never an extra occurrence of the vacuum product. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.ActualNativeCollarCompensatedStartup
open XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldPlaquetteCorners432(p:OldPlaquetteIndex n):Finset (Site n):=
  {p.1,advance p.1 p.2.1,advance p.1 p.2.2,
    advance (advance p.1 p.2.1) p.2.2}

def actualOldStartupTouched432(flags:Finset (Site n))(p:OldPlaquetteIndex n):Prop:=
  p.2.1<p.2.2 ∧ ¬Disjoint flags (actualOldPlaquetteCorners432 p)

/-- Actual original flag sites, NOT new source labels. The
complete original halo of a touched flag is used by the same
mixed restored-owner geometry as the original unmarked list. -/
structure ActualOldStartupFlagGeometry432 where
  flags:Finset (Site n)
  halo:{x:Site n // x∈flags}→Finset (Site n)
  contains:∀x,x.val∈halo x

namespace ActualOldStartupFlagGeometry432
variable (D:ActualOldStartupFlagGeometry432 (n:=n))

def mult (p:OldPlaquetteIndex n):ℕ:=
  if actualOldStartupTouched432 D.flags p then 1 else 0

abbrev Correction432:=Correction D.halo actualOldPlaquetteCorners432 D.mult
abbrev Owner432:=RestoredOwner D.halo actualOldPlaquetteCorners432 D.mult

/-- A single existing physical collar occurrence, never a
new seed. All flagged corners of the same positive p lie
in its one actual joined owner. -/
def occurrence432 (p:OldPlaquetteIndex n)(hp:actualOldStartupTouched432 D.flags p):
    D.Correction432:=
  ⟨p,⟨0,by
    obtain ⟨x,hmem⟩:=Finset.not_disjoint_iff_nonempty_inter.mp hp.2
    obtain ⟨hf,hp0⟩:=Finset.mem_inter.mp hmem
    have hhit:∃f,¬Disjoint (D.halo f) (actualOldPlaquetteCorners432 p):=
      ⟨⟨x,hf⟩,fun hd=>(Finset.disjoint_left.mp hd) (D.contains ⟨x,hf⟩) hp0⟩
    simp [omittedMultiplicity,D.mult,hp,hhit]⟩⟩

theorem oneOccurrence432(p:OldPlaquetteIndex n)(hp:actualOldStartupTouched432 D.flags p)
    (c:D.Correction432)(hc:c.1=p):c=D.occurrence432 p hp:=by
  obtain ⟨x,hmem⟩:=Finset.not_disjoint_iff_nonempty_inter.mp hp.2
  obtain ⟨hf,hp0⟩:=Finset.mem_inter.mp hmem
  have hhit:∃f,¬Disjoint (D.halo f) (actualOldPlaquetteCorners432 p):=
    ⟨⟨x,hf⟩,fun hd=>(Finset.disjoint_left.mp hd) (D.contains ⟨x,hf⟩) hp0⟩
  rcases c with ⟨q,j⟩
  change q=p at hc
  subst q
  have hlt:j.val<1:=by simpa [omittedMultiplicity,D.mult,hp,hhit] using j.isLt
  congr 1
  apply Fin.ext
  exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hlt)

def owner432(p:OldPlaquetteIndex n)(hp:actualOldStartupTouched432 D.flags p):D.Owner432:=
  restoredOwner D.halo actualOldPlaquetteCorners432 D.mult (.inr (D.occurrence432 p hp))

theorem ownerContainsTouchedFlag432(p:OldPlaquetteIndex n)
    (hp:actualOldStartupTouched432 D.flags p)(x:{x:Site n // x∈D.flags})
    (hx:x.val∈actualOldPlaquetteCorners432 p):
    D.owner432 p hp=restoredOwner D.halo actualOldPlaquetteCorners432 D.mult (.inl x):=by
  apply restoredOwnerOverlap
  intro hd
  exact (Finset.disjoint_left.mp hd.symm) (D.contains x) hx

end ActualOldStartupFlagGeometry432

/-- Literal original Startup(1) flag set: all four true
vertices of every physical positive failed plaquette. The
threshold t is fixed before any source variation. -/
def actualOldStartupFailed432(t:ℝ)(U:Config n):Finset (OldPlaquetteIndex n):=
  Finset.univ.filter (fun p=>p.2.1<p.2.2 ∧
    t<Real.sqrt (actualChordSquared (plaquette U p.1 p.2.1 p.2.2)))

def actualOldStartupFlags432(t:ℝ)(U:Config n):Finset (Site n):=
  (actualOldStartupFailed432 t U).biUnion actualOldPlaquetteCorners432

def actualOldStartupFlagGeometry432(t:ℝ)(U:Config n)(r:ℕ):
    ActualOldStartupFlagGeometry432 (n:=n) where
  flags:=actualOldStartupFlags432 t U
  halo x:=Finset.univ.filter (fun y=>
    XuGap.ActualNativeFaceSelectorBall851.nativeSupDist
      (XuGap.ActualGeneratedSeedGeometry851.toNativeSite x.val)
      (XuGap.ActualGeneratedSeedGeometry851.toNativeSite y)≤r)
  contains x:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [XuGap.ActualGeneratedSeedGeometry851.nativeSupSelf]
    omega

theorem actualOldStartupUntouchedChord432(t:ℝ)(U:Config n)(p:OldPlaquetteIndex n)
    (hp:p.2.1<p.2.2)
    (hn:¬actualOldStartupTouched432 (actualOldStartupFlags432 t U) p):
    Real.sqrt (actualChordSquared (plaquette U p.1 p.2.1 p.2.2))≤t:=by
  by_contra h
  have hfail:p∈actualOldStartupFailed432 t U:=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,lt_of_not_ge h⟩
  have hx:p.1∈actualOldPlaquetteCorners432 p:=by simp [actualOldPlaquetteCorners432]
  have hf:p.1∈actualOldStartupFlags432 t U:=Finset.mem_biUnion.mpr ⟨p,hfail,hx⟩
  exact hn ⟨hp,fun hd=>(Finset.disjoint_left.mp hd) hf hx⟩

def actualOldWilsonFactor432 (β:ℝ)(p:OldPlaquetteIndex n)(U:Config n):ℂ:=
  if p.2.1<p.2.2 then
    (Real.exp (-(β+2*actualCollarSlope)/2*
      actualChordSquared (plaquette U p.1 p.2.1 p.2.2)):ℂ)
  else 1

def actualOldCollarFactor432(p:OldPlaquetteIndex n)(U:Config n):ℂ:=
  if p.2.1<p.2.2 then (actualCompensatedCollar (plaquette U p.1 p.2.1 p.2.2):ℂ)
  else 1

theorem actualOldNormFactorSplit432(β:ℝ)(p:OldPlaquetteIndex n)(U:Config n):
    actualOldStartupNormFactor β p U=
      actualOldWilsonFactor432 β p U*actualOldCollarFactor432 p U:=by
  by_cases hp:p.2.1<p.2.2
  · simp only [actualOldStartupNormFactor,actualOldWilsonFactor432,actualOldCollarFactor432,if_pos hp]
    exact_mod_cast actualStartupCompensatedFactor β (plaquette U p.1 p.2.1 p.2.2)
  · simp [actualOldStartupNormFactor,actualOldWilsonFactor432,actualOldCollarFactor432,hp]

/-- Exact actual struck factor split. Along receipts are on the
same raw physical rotor and true normalized collar, not on
chart choices or an unrelated scalar curve. -/
theorem actualOldNormDensityHitSplit432(R:LinkRotation n)(β:ℝ)
    (p:OldPlaquetteIndex n)(U:Config n)
    (hw:Along R.flow (actualOldWilsonFactor432 β p) U)
    (hk:Along R.flow (actualOldCollarFactor432 p) U):
    actualOldStartupNormDensityHit R β p U=
      (velocity R.flow (actualOldWilsonFactor432 β p) U*actualOldCollarFactor432 p U+
        actualOldWilsonFactor432 β p U*velocity R.flow (actualOldCollarFactor432 p) U)*
      ∏q∈(Finset.univ:Finset (OldPlaquetteIndex n)).erase p,actualOldStartupNormFactor β q U:=by
  unfold actualOldStartupNormDensityHit velocity
  simp_rw [actualOldNormFactorSplit432 β p]
  have h:HasDerivAt (fun t=>actualOldWilsonFactor432 β p (R.flow.move t U)*
      actualOldCollarFactor432 p (R.flow.move t U)) _ 0:=hw.at_zero.mul hk.at_zero
  rw [h.deriv,R.flow.zero]
  ring

/-- Actual good collar protected logarithmic insertion, and
actual one-owner flagged collar replacement. The unmarked
product is unchanged in the protected branch; the flagged
branch never divides by k, including at its physical zeros. -/
def actualOldCollarReplacement432
    (D:ActualOldStartupFlagGeometry432 (n:=n))(R:LinkRotation n)(β:ℝ)
    (p:OldPlaquetteIndex n)(U:Config n):ℂ:=
  if actualOldStartupTouched432 D.flags p then
    actualOldWilsonFactor432 β p U*velocity R.flow (actualOldCollarFactor432 p) U*
      ∏q∈(Finset.univ:Finset (OldPlaquetteIndex n)).erase p,actualOldStartupNormFactor β q U
  else
    (velocity R.flow (actualOldCollarFactor432 p) U/actualOldCollarFactor432 p U)*
      ∏q:OldPlaquetteIndex n,actualOldStartupNormFactor β q U

theorem actualOldCollarReplacementExact432
    (D:ActualOldStartupFlagGeometry432 (n:=n))(R:LinkRotation n)(β:ℝ)
    (p:OldPlaquetteIndex n)(U:Config n)
    (hgood:¬actualOldStartupTouched432 D.flags p→actualOldCollarFactor432 p U≠0):
    actualOldCollarReplacement432 D R β p U=
      actualOldWilsonFactor432 β p U*velocity R.flow (actualOldCollarFactor432 p) U*
      ∏q∈(Finset.univ:Finset (OldPlaquetteIndex n)).erase p,actualOldStartupNormFactor β q U:=by
  unfold actualOldCollarReplacement432
  split
  · rfl
  · rename_i hp
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ p),actualOldNormFactorSplit432 β p U]
    field_simp [hgood hp]
    ring

end
end XuGap.ActualMicroscopicRowsU01
