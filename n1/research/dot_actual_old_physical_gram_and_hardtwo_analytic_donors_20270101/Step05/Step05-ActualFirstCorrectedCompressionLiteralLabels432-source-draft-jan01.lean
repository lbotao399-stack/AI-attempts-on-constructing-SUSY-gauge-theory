import Step05ActualCountablePathLiteralLabel432
import ActualCompressionPathReadAgreement432

/-! Actual compression AF/AG and row-branch extensions of the native
checked literal label identity algebra. Their Path lookup chooses
the SAME physical component and primitive dependent label; numerical
wave and distinct W/X data are not part of those label types. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
namespace ActualCountablePathReadAgreement432
variable {I J K Read:Type}{agree:Read→Prop}

theorem literal_row {A A':ActualCountableColorPath I K Read}{B B':ActualCountableColorPath J K Read}
    {hA:ActualCountablePathReadAgreement432 A A' agree}
    {hB:ActualCountablePathReadAgreement432 B B' agree}
    (ha:LiteralLabels hA)(hb:LiteralLabels hB):LiteralLabels (hA.row hB):=by
  constructor
  · funext i j
    cases i with
    | inl i=>exact congrFun (congrFun ha.types i) j
    | inr i=>exact congrFun (congrFun hb.types i) j
  · intro i j p
    cases i with
    | inl i=>exact ha.labels i j p
    | inr i=>exact hb.labels i j p

theorem literal_left {A B:ActualCountableColorPath (I⊕J) K Read}
    {h:ActualCountablePathReadAgreement432 A B agree}
    (hh:LiteralLabels h):LiteralLabels h.left:=by
  constructor
  · funext i j;exact congrFun (congrFun hh.types (.inl i)) j
  · intro i j p;exact hh.labels (.inl i) j p

theorem literal_right {A B:ActualCountableColorPath (I⊕J) K Read}
    {h:ActualCountablePathReadAgreement432 A B agree}
    (hh:LiteralLabels h):LiteralLabels h.right:=by
  constructor
  · funext i j;exact congrFun (congrFun hh.types (.inr i)) j
  · intro i j p;exact hh.labels (.inr i) j p

variable {N M:ℕ+}
variable {S S':ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
variable {P P' B B':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
variable {H H' C C':ActualCountableColorPath (SpinSite M) (SpinSite M) Read}
variable {Z Z':ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read}
variable {KT KT':ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read}

theorem literal_AF {hs:ActualCountablePathReadAgreement432 S S' agree}(h:LiteralLabels hs)(z:ℂ):
    LiteralLabels (hs.AF z):=by
  constructor
  · funext i j
    cases i with
    | inl i=>rfl
    | inr i=>exact congrFun (congrFun (literal_adj h).types i.val) j
  · intro i j p
    cases i with
    | inl i=>rfl
    | inr i=>exact (literal_adj h).labels i.val j p

theorem literal_AG {hs:ActualCountablePathReadAgreement432 S S' agree}(h:LiteralLabels hs)(z:ℂ):
    LiteralLabels (hs.AG z):=by
  constructor
  · funext i j
    cases i with
    | inl i=>exact congrFun (congrFun h.types i.val) j
    | inr i=>rfl
  · intro i j p
    cases i with
    | inl i=>exact h.labels i.val j p
    | inr i=>rfl

variable {hs:ActualCountablePathReadAgreement432 S S' agree}
  {hp:ActualCountablePathReadAgreement432 P P' agree}
  {hb:ActualCountablePathReadAgreement432 B B' agree}
  {hh:ActualCountablePathReadAgreement432 H H' agree}
  {hz:ActualCountablePathReadAgreement432 Z Z' agree}
  {hk:ActualCountablePathReadAgreement432 KT KT' agree}

theorem literal_gram(hS:LiteralLabels hs)(hP:LiteralLabels hp)
    (hB:LiteralLabels hb)(hH:LiteralLabels hh)(z:ℂ):
    LiteralLabels (hs.gram hp hb hh z):=
  literal_add
    (literal_mul (literal_mul (literal_mul (literal_AF hS z) hB) hP)
      (literal_adj (literal_mul (literal_AF hS (star z)) hB)))
    (literal_mul (literal_mul (literal_AG hS z)
      (literal_add (literal_refl _) (literal_scale (-1) hH))) (literal_adj (literal_AG hS (star z))))

theorem literal_KT(hS:LiteralLabels hs)(hP:LiteralLabels hp)
    (hB:LiteralLabels hb)(hH:LiteralLabels hh)(hZ:LiteralLabels hz)(z:ℂ):
    LiteralLabels (hs.KT hp hb hh hz z):=
  literal_row
    (literal_mul (literal_mul hP (literal_adj (literal_mul (literal_AF hS (star z)) hB))) hZ)
    (literal_mul (literal_mul (literal_add (literal_refl _) (literal_scale (-1) hH))
      (literal_adj (literal_AG hS (star z)))) hZ)

theorem literal_internal(hS:LiteralLabels hs)(hB:LiteralLabels hb)(hK:LiteralLabels hk)(z:ℂ):
    LiteralLabels (hs.internal hb hk z):=
  literal_mul (literal_mul hB (literal_left hK)) (literal_AF hS z)

theorem literal_particleEnd(hS:LiteralLabels hs)(hK:LiteralLabels hk)(z:ℂ):
    LiteralLabels (hs.particleEnd hk z):=
  literal_mul (literal_right hK) (literal_AF hS z)

theorem literal_holeEnd(hS:LiteralLabels hs)(hB:LiteralLabels hb)(hH:LiteralLabels hh)(hK:LiteralLabels hk)(z:ℂ):
    LiteralLabels (hs.holeEnd hb hh hk z):=
  literal_mul (literal_mul (literal_mul hB (literal_left hK)) (literal_AG hS z)) hH

end ActualCountablePathReadAgreement432
end Step17Source.Occupied.Marked
