import ActualOldHistoryRectangularShapeSquare432

/-! Exact comparison between the existing physical read-map
composition and its explicit lift-isomorphism projection.
Power/series need actual induction, not defeq at variable n. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
noncomputable section
namespace ActualCountablePathReadAgreement432
variable {I J K Read:Type}{agree:Read→Prop}
def liftIso {A B:ActualCountableColorPath I J Read}
    (h:ActualCountablePathReadAgreement432 A B agree):ActualOldColorPathLiftIso432 A B:=
  ⟨h.shape,h.sameLift⟩

@[simp] theorem liftIso_refl(A:ActualCountableColorPath I J Read):
    (ActualCountablePathReadAgreement432.refl (agree:=agree) A).liftIso=
      ActualOldColorPathLiftIso432.refl A:=rfl

@[simp] theorem liftIso_add {A A' B B':ActualCountableColorPath I J Read}
    (u:ActualCountablePathReadAgreement432 A A' agree)(v:ActualCountablePathReadAgreement432 B B' agree):
    (u.add v).liftIso=u.liftIso.add v.liftIso:=rfl

@[simp] theorem liftIso_mul {A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    (u:ActualCountablePathReadAgreement432 A A' agree)(v:ActualCountablePathReadAgreement432 B B' agree):
    (u.mul v).liftIso=u.liftIso.mul v.liftIso:=rfl

@[simp] theorem liftIso_scale {A B:ActualCountableColorPath I J Read}
    (u:ActualCountablePathReadAgreement432 A B agree)(c:ℂ):
    (u.scale c).liftIso=u.liftIso.scale c c:=rfl

@[simp] theorem liftIso_adj {A B:ActualCountableColorPath I J Read}
    (u:ActualCountablePathReadAgreement432 A B agree):
    u.adj.liftIso=u.liftIso.adj:=rfl

@[simp] theorem liftIso_pow [DecidableEq I]{A B:ActualCountableColorPath I I Read}
    (u:ActualCountablePathReadAgreement432 A B agree)(n:ℕ):
    (u.pow n).liftIso=u.liftIso.pow n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [ActualCountablePathReadAgreement432.pow,ActualOldColorPathLiftIso432.pow,ih]

@[simp] theorem liftIso_series {A B:ℕ→ActualCountableColorPath I J Read}
    (h:∀n,ActualCountablePathReadAgreement432 (A n) (B n) agree)(c:ℕ→ℂ):
    (ActualCountablePathReadAgreement432.series c h).liftIso=
      ActualOldColorPathLiftIso432.series (fun n=>(h n).liftIso) c c:=rfl

variable {N M:ℕ+}
variable {S S':ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
variable {P P' B B':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
variable {H H':ActualCountableColorPath (SpinSite M) (SpinSite M) Read}
@[simp] theorem liftIso_AF(h:ActualCountablePathReadAgreement432 S S' agree)(z:ℂ):
    (h.AF z).liftIso=h.liftIso.AF z z:=rfl
@[simp] theorem liftIso_AG(h:ActualCountablePathReadAgreement432 S S' agree)(z:ℂ):
    (h.AG z).liftIso=h.liftIso.AG z z:=rfl
@[simp] theorem liftIso_gram
    (hs:ActualCountablePathReadAgreement432 S S' agree)
    (hp:ActualCountablePathReadAgreement432 P P' agree)
    (hb:ActualCountablePathReadAgreement432 B B' agree)
    (hh:ActualCountablePathReadAgreement432 H H' agree)(z:ℂ):
    (hs.gram hp hb hh z).liftIso=hs.liftIso.gram hp.liftIso hb.liftIso hh.liftIso z z:=by
  simp [ActualCountablePathReadAgreement432.gram,ActualOldColorPathLiftIso432.gram]

end ActualCountablePathReadAgreement432
end
end Step17Source.Occupied.Marked
