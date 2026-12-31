import ActualCountablePathReadAgreement432
import ActualOccupiedCountablePhysicalEnds432

/-! Exact actual compression and rectangular path read registration,
composing existing literal constructors. Trial adjoints evaluate
actual AF/AG at star z before adjoint, matching original analytic
row source. No alternative Gram inverse or independently chosen
hole bank. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
namespace ActualCountablePathReadAgreement432
variable {I J K Read:Type}{agree:Read→Prop}

def row {A A':ActualCountableColorPath I K Read}{B B':ActualCountableColorPath J K Read}
    (hA:ActualCountablePathReadAgreement432 A A' agree)
    (hB:ActualCountablePathReadAgreement432 B B' agree):
    ActualCountablePathReadAgreement432 (A.row B) (A'.row B') agree where
  shape i j:=match i with
    | .inl p=>hA.shape p j
    | .inr q=>hB.shape q j
  sameLift i j p:=by cases i with
    | inl i=>exact hA.sameLift i j p
    | inr i=>exact hB.sameLift i j p
  sameReads i j p:=by cases i with
    | inl i=>exact hA.sameReads i j p
    | inr i=>exact hB.sameReads i j p
  sameWeight i j p:=by cases i with
    | inl i=>exact hA.sameWeight i j p
    | inr i=>exact hB.sameWeight i j p
  coefficient i j p h:=by cases i with
    | inl i=>exact hA.coefficient i j p h
    | inr i=>exact hB.coefficient i j p h

def left {A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432 A.left B.left agree where
  shape i j:=h.shape (.inl i) j
  sameLift i j p:=h.sameLift (.inl i) j p
  sameReads i j p:=h.sameReads (.inl i) j p
  sameWeight i j p:=h.sameWeight (.inl i) j p
  coefficient i j p hp:=h.coefficient (.inl i) j p hp

def right {A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432 A.right B.right agree where
  shape i j:=h.shape (.inr i) j
  sameLift i j p:=h.sameLift (.inr i) j p
  sameReads i j p:=h.sameReads (.inr i) j p
  sameWeight i j p:=h.sameWeight (.inr i) j p
  coefficient i j p hp:=h.coefficient (.inr i) j p hp

variable {N M:ℕ+}
variable {S S':ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
variable {P P' B B':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
variable {H H' C C':ActualCountableColorPath (SpinSite M) (SpinSite M) Read}
variable {Z Z':ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read}
variable {KT KT':ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read}

def AF (h:ActualCountablePathReadAgreement432 S S' agree)(z:ℂ):
    ActualCountablePathReadAgreement432 (actualColorAF S z) (actualColorAF S' z) agree where
  shape i j:=match i with
    | .inl _=>Equiv.refl _
    | .inr q=>h.adj.shape q.val j
  sameLift i j p:=by cases i with
    | inl i=>rfl
    | inr i=>exact h.adj.sameLift i.val j p
  sameReads i j p:=by cases i with
    | inl i=>rfl
    | inr i=>exact h.adj.sameReads i.val j p
  sameWeight i j p:=by cases i with
    | inl i=>rfl
    | inr i=>exact h.adj.sameWeight i.val j p
  coefficient i j p hp:=by cases i with
    | inl i=>rfl
    | inr i=>exact congrArg (Complex.exp (z/2) • ·) (h.adj.coefficient i.val j p hp)

def AG (h:ActualCountablePathReadAgreement432 S S' agree)(z:ℂ):
    ActualCountablePathReadAgreement432 (actualColorAG S z) (actualColorAG S' z) agree where
  shape i j:=match i with
    | .inl p=>h.shape p.val j
    | .inr _=>Equiv.refl _
  sameLift i j p:=by cases i with
    | inl i=>exact h.sameLift i.val j p
    | inr i=>rfl
  sameReads i j p:=by cases i with
    | inl i=>exact h.sameReads i.val j p
    | inr i=>rfl
  sameWeight i j p:=by cases i with
    | inl i=>exact h.sameWeight i.val j p
    | inr i=>rfl
  coefficient i j p hp:=by cases i with
    | inl i=>exact congrArg (Complex.exp (z/2) • ·) (h.coefficient i.val j p hp)
    | inr i=>rfl

def gram (hs:ActualCountablePathReadAgreement432 S S' agree)
    (hp:ActualCountablePathReadAgreement432 P P' agree)
    (hb:ActualCountablePathReadAgreement432 B B' agree)
    (hh:ActualCountablePathReadAgreement432 H H' agree)(z:ℂ):
    ActualCountablePathReadAgreement432 (actualColorGram S P B H z)
      (actualColorGram S' P' B' H' z) agree:=
  ((((hs.AF z).mul hb).mul hp).mul (((hs.AF (star z)).mul hb).adj)).add
    (((hs.AG z).mul ((refl ActualCountableColorPath.one).add (hh.scale (-1)))).mul
      (hs.AG (star z)).adj)

def KT (hs:ActualCountablePathReadAgreement432 S S' agree)
    (hp:ActualCountablePathReadAgreement432 P P' agree)
    (hb:ActualCountablePathReadAgreement432 B B' agree)
    (hh:ActualCountablePathReadAgreement432 H H' agree)
    (hz:ActualCountablePathReadAgreement432 Z Z' agree)(z:ℂ):
    ActualCountablePathReadAgreement432 (actualColorKT S P B H Z z)
      (actualColorKT S' P' B' H' Z' z) agree:=
  (((hp.mul (((hs.AF (star z)).mul hb).adj)).mul hz)).row
    (((((refl ActualCountableColorPath.one).add (hh.scale (-1))).mul
      (hs.AG (star z)).adj)).mul hz)

def internal (hs:ActualCountablePathReadAgreement432 S S' agree)
    (hb:ActualCountablePathReadAgreement432 B B' agree)
    (hk:ActualCountablePathReadAgreement432 KT KT' agree)(z:ℂ):
    ActualCountablePathReadAgreement432 (actualColorInternal S B KT z)
      (actualColorInternal S' B' KT' z) agree:=
  (hb.mul hk.left).mul (hs.AF z)

def particleEnd (hs:ActualCountablePathReadAgreement432 S S' agree)
    (hk:ActualCountablePathReadAgreement432 KT KT' agree)(z:ℂ):
    ActualCountablePathReadAgreement432 (actualColorParticleEnd S KT z)
      (actualColorParticleEnd S' KT' z) agree:=
  hk.right.mul (hs.AF z)

def holeEnd (hs:ActualCountablePathReadAgreement432 S S' agree)
    (hb:ActualCountablePathReadAgreement432 B B' agree)
    (hh:ActualCountablePathReadAgreement432 H H' agree)
    (hk:ActualCountablePathReadAgreement432 KT KT' agree)(z:ℂ):
    ActualCountablePathReadAgreement432 (actualColorHoleEnd S B H KT z)
      (actualColorHoleEnd S' B' H' KT' z) agree:=
  ((hb.mul hk.left).mul (hs.AG z)).mul hh

def outGraph (hs:ActualCountablePathReadAgreement432 S S' agree)
    (hh:ActualCountablePathReadAgreement432 H H' agree)
    (hc:ActualCountablePathReadAgreement432 C C' agree)
    (hk:ActualCountablePathReadAgreement432 KT KT' agree)(z:ℂ):
    ActualCountablePathReadAgreement432 (actualColorOutputGraph S H C KT z)
      (actualColorOutputGraph S' H' C' KT' z) agree:=
  (((hk.right.mul (hs.AG z)).mul hh).scale (-1)).add (hc.scale (-1))

end ActualCountablePathReadAgreement432
end
end Step17Source.Occupied.Marked
