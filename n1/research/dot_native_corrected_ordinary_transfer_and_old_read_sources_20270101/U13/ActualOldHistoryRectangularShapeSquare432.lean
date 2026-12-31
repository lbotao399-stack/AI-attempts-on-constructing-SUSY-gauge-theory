import ActualOldHistoryPathShapeSquare432

/-! Literal rectangular compression shape-square algebra on
the actual original AF/AG, previous stationary C, Gram and KT.
All corners may have different numerical wave/contour; only
structural labels commute. -/
namespace Step17Source.Occupied.Marked
open ActualOldColorPathLiftIso432
noncomputable section
variable {N M:ℕ+}{Read:Type}
namespace ActualOldPathShapeSquare432
variable {S1 S2 S3 S4:ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
variable {sr:ActualOldColorPathLiftIso432 S1 S2}{su:ActualOldColorPathLiftIso432 S1 S3}
variable {sv:ActualOldColorPathLiftIso432 S2 S4}{sf:ActualOldColorPathLiftIso432 S3 S4}

theorem AF(hS:ActualOldPathShapeSquare432 sr su sv sf)(a b c d:ℂ):
    ActualOldPathShapeSquare432 (sr.AF a b) (su.AF a c) (sv.AF b d) (sf.AF c d):=by
  intro i j p
  cases i with
  | inl q=>rfl
  | inr q=>exact hS j q.val p

theorem AG(hS:ActualOldPathShapeSquare432 sr su sv sf)(a b c d:ℂ):
    ActualOldPathShapeSquare432 (sr.AG a b) (su.AG a c) (sv.AG b d) (sf.AG c d):=by
  intro i j p
  cases i with
  | inl q=>exact hS q.val j p
  | inr q=>rfl

variable {P1 P2 P3 P4 B1 B2 B3 B4:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
variable {pr:ActualOldColorPathLiftIso432 P1 P2}{pu:ActualOldColorPathLiftIso432 P1 P3}
variable {pv:ActualOldColorPathLiftIso432 P2 P4}{pf:ActualOldColorPathLiftIso432 P3 P4}
variable {br:ActualOldColorPathLiftIso432 B1 B2}{bu:ActualOldColorPathLiftIso432 B1 B3}
variable {bv:ActualOldColorPathLiftIso432 B2 B4}{bf:ActualOldColorPathLiftIso432 B3 B4}
variable {H1 H2 H3 H4:ActualCountableColorPath (SpinSite M) (SpinSite M) Read}
variable {hr:ActualOldColorPathLiftIso432 H1 H2}{hu:ActualOldColorPathLiftIso432 H1 H3}
variable {hv:ActualOldColorPathLiftIso432 H2 H4}{hf:ActualOldColorPathLiftIso432 H3 H4}

theorem stationaryC(hB:ActualOldPathShapeSquare432 br bu bv bf)
    (hP:ActualOldPathShapeSquare432 pr pu pv pf):
    ActualOldPathShapeSquare432 (br.stationaryC pr) (bu.stationaryC pu)
      (bv.stationaryC pv) (bf.stationaryC pf):=
  mul (mul (add (refl _) (scale hP (-1) (-1) (-1) (-1))) hB) hP

theorem gram(hS:ActualOldPathShapeSquare432 sr su sv sf)
    (hP:ActualOldPathShapeSquare432 pr pu pv pf)
    (hB:ActualOldPathShapeSquare432 br bu bv bf)
    (hH:ActualOldPathShapeSquare432 hr hu hv hf)(a b c d:ℂ):
    ActualOldPathShapeSquare432 (sr.gram pr br hr a b) (su.gram pu bu hu a c)
      (sv.gram pv bv hv b d) (sf.gram pf bf hf c d):=
  add (mul (mul (mul (AF hS a b c d) hB) hP)
    (adj (mul (AF hS (star a) (star b) (star c) (star d)) hB)))
    (mul (mul (AG hS a b c d) (add (refl _) (scale hH (-1) (-1) (-1) (-1))))
      (adj (AG hS (star a) (star b) (star c) (star d))))

variable {A1 A2 A3 A4:ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read}
variable {ar:ActualOldColorPathLiftIso432 A1 A2}{au:ActualOldColorPathLiftIso432 A1 A3}
variable {av:ActualOldColorPathLiftIso432 A2 A4}{af:ActualOldColorPathLiftIso432 A3 A4}

theorem compressionProduct(hS:ActualOldPathShapeSquare432 sr su sv sf)
    (hP:ActualOldPathShapeSquare432 pr pu pv pf)
    (hB:ActualOldPathShapeSquare432 br bu bv bf)
    (hH:ActualOldPathShapeSquare432 hr hu hv hf)
    (hA:ActualOldPathShapeSquare432 ar au av af)(a b c d ζ ξ τ θ:ℂ):
    ActualOldPathShapeSquare432 (sr.compressionProduct pr br hr ar a b ζ ξ)
      (su.compressionProduct pu bu hu au a c ζ τ)
      (sv.compressionProduct pv bv hv av b d ξ θ)
      (sf.compressionProduct pf bf hf c d τ θ):=
  mul (add (gram hS hP hB hH a b c d) (scale (refl _) (-ζ) (-ξ) (-τ) (-θ))) hA

theorem KT(hS:ActualOldPathShapeSquare432 sr su sv sf)
    (hP:ActualOldPathShapeSquare432 pr pu pv pf)
    (hB:ActualOldPathShapeSquare432 br bu bv bf)
    (hH:ActualOldPathShapeSquare432 hr hu hv hf)
    (hA:ActualOldPathShapeSquare432 ar au av af)(a b c d:ℂ):
    ActualOldPathShapeSquare432 (sr.KT pr br hr ar a b)
      (su.KT pu bu hu au a c) (sv.KT pv bv hv av b d) (sf.KT pf bf hf c d):=
  row (mul (mul hP (adj (mul (AF hS (star a) (star b) (star c) (star d)) hB))) hA)
    (mul (mul (add (refl _) (scale hH (-1) (-1) (-1) (-1)))
      (adj (AG hS (star a) (star b) (star c) (star d)))) hA)
end ActualOldPathShapeSquare432
end
end Step17Source.Occupied.Marked
