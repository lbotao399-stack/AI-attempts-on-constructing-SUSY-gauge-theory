import ActualOldColorPathLiftIso432

/-! Explicit original rectangular path-lift isomorphism. Preserve
actual AF/AG branch, source/target vertices, star wave before
adjoint, and independent shape of wave numeric coefficient.
No rfl across a variable Neumann power. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}
namespace ActualOldColorPathLiftIso432
def AF {S S':ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    (u:ActualOldColorPathLiftIso432 S S')(z w:ℂ):
    ActualOldColorPathLiftIso432 (actualColorAF S z) (actualColorAF S' w) where
  shape i j:=match i with | .inl _=>Equiv.refl _ | .inr q=>(u.adj).shape q.val j
  lift i j p:=by cases i with
    | inl q=>rfl
    | inr q=>exact (u.adj).lift q.val j p

def AG {S S':ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    (u:ActualOldColorPathLiftIso432 S S')(z w:ℂ):
    ActualOldColorPathLiftIso432 (actualColorAG S z) (actualColorAG S' w) where
  shape i j:=match i with | .inl q=>u.shape q.val j | .inr _=>Equiv.refl _
  lift i j p:=by cases i with
    | inl q=>exact u.lift q.val j p
    | inr q=>rfl

def stationaryC {G G' P P':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (u:ActualOldColorPathLiftIso432 G G')(v:ActualOldColorPathLiftIso432 P P'):
    ActualOldColorPathLiftIso432 (actualColorStationaryC G P) (actualColorStationaryC G' P'):=
  (((refl _).add (v.scale (-1) (-1))).mul u).mul v

def gram {S S':ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    {P P' B B':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    {H H':ActualCountableColorPath (SpinSite M) (SpinSite M) Read}
    (uS:ActualOldColorPathLiftIso432 S S')(uP:ActualOldColorPathLiftIso432 P P')
    (uB:ActualOldColorPathLiftIso432 B B')(uH:ActualOldColorPathLiftIso432 H H')
    (z w:ℂ):ActualOldColorPathLiftIso432 (actualColorGram S P B H z) (actualColorGram S' P' B' H' w):=
  let RF:=(uS.AF z w).mul uB
  let RFsharp:=((uS.AF (star z) (star w)).mul uB).adj
  let RG:=uS.AG z w
  let RGsharp:=(uS.AG (star z) (star w)).adj
  let Hc:=(refl _).add (uH.scale (-1) (-1))
  ((RF.mul uP).mul RFsharp).add ((RG.mul Hc).mul RGsharp)

def KT {S S':ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    {P P' B B':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    {H H':ActualCountableColorPath (SpinSite M) (SpinSite M) Read}
    {A A':ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read}
    (uS:ActualOldColorPathLiftIso432 S S')(uP:ActualOldColorPathLiftIso432 P P')
    (uB:ActualOldColorPathLiftIso432 B B')(uH:ActualOldColorPathLiftIso432 H H')
    (uA:ActualOldColorPathLiftIso432 A A')(z w:ℂ):
    ActualOldColorPathLiftIso432 (actualColorKT S P B H A z) (actualColorKT S' P' B' H' A' w):=
  let F:=(uP.mul ((uS.AF (star z) (star w)).mul uB).adj).mul uA
  let G:=(((refl _).add (uH.scale (-1) (-1))).mul (uS.AG (star z) (star w)).adj).mul uA
  F.row G

def compressionProduct {S S':ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    {P P' B B':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    {H H':ActualCountableColorPath (SpinSite M) (SpinSite M) Read}
    {A A':ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read}
    (uS:ActualOldColorPathLiftIso432 S S')(uP:ActualOldColorPathLiftIso432 P P')
    (uB:ActualOldColorPathLiftIso432 B B')(uH:ActualOldColorPathLiftIso432 H H')
    (uA:ActualOldColorPathLiftIso432 A A')(z w ζ ξ:ℂ):
    ActualOldColorPathLiftIso432 (actualCompressionProductBank S P B H z ζ A)
      (actualCompressionProductBank S' P' B' H' w ξ A'):=
  ((gram uS uP uB uH z w).add ((refl _).scale (-ζ) (-ξ))).mul uA

def compressionInverse {A A' E E':ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read}
    (uA:ActualOldColorPathLiftIso432 A A')(uE:ActualOldColorPathLiftIso432 E E'):
    ActualOldColorPathLiftIso432 (actualCompressionCountableInverse A E)
      (actualCompressionCountableInverse A' E'):=
  uA.mul (series (pow uE) (fun _=>1) (fun _=>1))

def internal {S S':ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    {B B':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    {KT0 KT1:ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read}
    (uS:ActualOldColorPathLiftIso432 S S')(uB:ActualOldColorPathLiftIso432 B B')
    (uKT:ActualOldColorPathLiftIso432 KT0 KT1)(z w:ℂ):
    ActualOldColorPathLiftIso432 (actualColorInternal S B KT0 z) (actualColorInternal S' B' KT1 w):=
  (uB.mul uKT.left).mul (uS.AF z w)

def particle {S S':ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    {KT0 KT1:ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read}
    (uS:ActualOldColorPathLiftIso432 S S')(uKT:ActualOldColorPathLiftIso432 KT0 KT1)(z w:ℂ):
    ActualOldColorPathLiftIso432 (actualColorParticleEnd S KT0 z) (actualColorParticleEnd S' KT1 w):=
  uKT.right.mul (uS.AF z w)
def hole {S S':ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    {B B':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    {H H':ActualCountableColorPath (SpinSite M) (SpinSite M) Read}
    {KT0 KT1:ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read}
    (uS:ActualOldColorPathLiftIso432 S S')(uB:ActualOldColorPathLiftIso432 B B')
    (uH:ActualOldColorPathLiftIso432 H H')(uKT:ActualOldColorPathLiftIso432 KT0 KT1)(z w:ℂ):
    ActualOldColorPathLiftIso432 (actualColorHoleEnd S B H KT0 z) (actualColorHoleEnd S' B' H' KT1 w):=
  ((uB.mul uKT.left).mul (uS.AG z w)).mul uH
def graph {S S':ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    {H H' G G':ActualCountableColorPath (SpinSite M) (SpinSite M) Read}
    {KT0 KT1:ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read}
    (uS:ActualOldColorPathLiftIso432 S S')(uH:ActualOldColorPathLiftIso432 H H')
    (uG:ActualOldColorPathLiftIso432 G G')(uKT:ActualOldColorPathLiftIso432 KT0 KT1)(z w:ℂ):
    ActualOldColorPathLiftIso432 (actualColorOutputGraph S H G KT0 z) (actualColorOutputGraph S' H' G' KT1 w):=
  (((uKT.right.mul (uS.AG z w)).mul uH).scale (-1) (-1)).add (uG.scale (-1) (-1))

end ActualOldColorPathLiftIso432
end
end Step17Source.Occupied.Marked
