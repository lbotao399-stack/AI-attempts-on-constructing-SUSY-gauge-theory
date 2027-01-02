import ActualCorrectedSymWickShapeSquareJan02
import ActualCorrectedSymGraphShapeReadJan02

/-! Exact shape triangle on the literal original countable grammar.
Unlike comparing only to a flat bank, this proves composition of
actual three physical fits at fixed geometry. Source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
variable {I J K Read:Type}
def ActualPhysicalShapeTriangleJan02 {A B C:ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A B)(v:ActualOldColorPathLiftIso432 B C)
    (w:ActualOldColorPathLiftIso432 A C):Prop:=
  ∀i j p,v.shape i j (u.shape i j p)=w.shape i j p
namespace ActualPhysicalShapeTriangleJan02
variable {A B C:ActualCountableColorPath I J Read}
variable {u:ActualOldColorPathLiftIso432 A B}{v:ActualOldColorPathLiftIso432 B C}
variable {w:ActualOldColorPathLiftIso432 A C}
theorem refl(A:ActualCountableColorPath I J Read):ActualPhysicalShapeTriangleJan02
    (ActualOldColorPathLiftIso432.refl A) (ActualOldColorPathLiftIso432.refl A)
    (ActualOldColorPathLiftIso432.refl A):=by intro i j p;rfl
theorem scale(h:ActualPhysicalShapeTriangleJan02 u v w)(a b c:ℂ):
    ActualPhysicalShapeTriangleJan02 (u.scale a b) (v.scale b c) (w.scale a c):=h
theorem adj(h:ActualPhysicalShapeTriangleJan02 u v w):
    ActualPhysicalShapeTriangleJan02 u.adj v.adj w.adj:=fun i j p=>h j i p
theorem add {A' B' C':ActualCountableColorPath I J Read}
    {u':ActualOldColorPathLiftIso432 A' B'}{v':ActualOldColorPathLiftIso432 B' C'}
    {w':ActualOldColorPathLiftIso432 A' C'}
    (h:ActualPhysicalShapeTriangleJan02 u v w)(h':ActualPhysicalShapeTriangleJan02 u' v' w'):
    ActualPhysicalShapeTriangleJan02 (u.add u') (v.add v') (w.add w'):=by
  intro i j p
  cases p with
  | inl p=>exact congrArg Sum.inl (h i j p)
  | inr p=>exact congrArg Sum.inr (h' i j p)
theorem mul {A' B' C':ActualCountableColorPath J K Read}
    {u':ActualOldColorPathLiftIso432 A' B'}{v':ActualOldColorPathLiftIso432 B' C'}
    {w':ActualOldColorPathLiftIso432 A' C'}
    (h:ActualPhysicalShapeTriangleJan02 u v w)(h':ActualPhysicalShapeTriangleJan02 u' v' w'):
    ActualPhysicalShapeTriangleJan02 (u.mul u') (v.mul v') (w.mul w'):=by
  intro i k p
  rcases p with ⟨j,p,q⟩
  exact congrArg (fun z=>⟨j,z⟩) (Prod.ext (h i j p) (h' j k q))
theorem series {A B C:ℕ→ActualCountableColorPath I J Read}
    {u:∀n,ActualOldColorPathLiftIso432 (A n) (B n)}
    {v:∀n,ActualOldColorPathLiftIso432 (B n) (C n)}
    {w:∀n,ActualOldColorPathLiftIso432 (A n) (C n)}
    (h:∀n,ActualPhysicalShapeTriangleJan02 (u n) (v n) (w n))(a b c:ℕ→ℂ):
    ActualPhysicalShapeTriangleJan02 (ActualOldColorPathLiftIso432.series u a b)
      (ActualOldColorPathLiftIso432.series v b c) (ActualOldColorPathLiftIso432.series w a c):=by
  intro i j p
  rcases p with ⟨n,p⟩
  exact congrArg (fun q=>⟨n,q⟩) (h n i j p)
theorem pow [DecidableEq I] {A B C:ActualCountableColorPath I I Read}
    {u:ActualOldColorPathLiftIso432 A B}{v:ActualOldColorPathLiftIso432 B C}
    {w:ActualOldColorPathLiftIso432 A C}
    (h:ActualPhysicalShapeTriangleJan02 u v w)(n:ℕ):
    ActualPhysicalShapeTriangleJan02 (u.pow n) (v.pow n) (w.pow n):=by
  induction n with
  | zero=>exact refl ActualCountableColorPath.one
  | succ n ih=>exact mul h ih
theorem row {A B C:ActualCountableColorPath I K Read}
    {u:ActualOldColorPathLiftIso432 A B}{v:ActualOldColorPathLiftIso432 B C}
    {w:ActualOldColorPathLiftIso432 A C}
    {A' B' C':ActualCountableColorPath J K Read}
    {u':ActualOldColorPathLiftIso432 A' B'}{v':ActualOldColorPathLiftIso432 B' C'}
    {w':ActualOldColorPathLiftIso432 A' C'}
    (h:ActualPhysicalShapeTriangleJan02 u v w)(h':ActualPhysicalShapeTriangleJan02 u' v' w'):
    ActualPhysicalShapeTriangleJan02 (u.row u') (v.row v') (w.row w'):=by
  intro i j p
  cases i with
  | inl i=>exact h i j p
  | inr i=>exact h' i j p
theorem left {A B C:ActualCountableColorPath (I⊕J) K Read}
    {u:ActualOldColorPathLiftIso432 A B}{v:ActualOldColorPathLiftIso432 B C}
    {w:ActualOldColorPathLiftIso432 A C}(h:ActualPhysicalShapeTriangleJan02 u v w):
    ActualPhysicalShapeTriangleJan02 u.left v.left w.left:=fun i j p=>h (.inl i) j p
theorem right {A B C:ActualCountableColorPath (I⊕J) K Read}
    {u:ActualOldColorPathLiftIso432 A B}{v:ActualOldColorPathLiftIso432 B C}
    {w:ActualOldColorPathLiftIso432 A C}(h:ActualPhysicalShapeTriangleJan02 u v w):
    ActualPhysicalShapeTriangleJan02 u.right v.right w.right:=fun i j p=>h (.inr i) j p

variable {N:ℕ+}
variable {A B C:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
variable {u:ActualOldColorPathLiftIso432 A B}{v:ActualOldColorPathLiftIso432 B C}
variable {w:ActualOldColorPathLiftIso432 A C}
theorem spinSpatial(hS:ActualPhysicalShapeTriangleJan02 u v w)
    (h:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualPhysicalShapeTriangleJan02 (u.spinSpatial h t) (v.spinSpatial h t) (w.spinSpatial h t):=by
  intro i j p
  exact congrArg (fun q=>⟨p.1,⟨p.2.1,q⟩⟩)
    (hS (actualStationaryHSpatialInv h t i.1,p.1)
      (actualStationaryHSpatialInv h t j.1,p.2.1) p.2.2)
theorem spinRealityImage(hS:ActualPhysicalShapeTriangleJan02 u v w):
    ActualPhysicalShapeTriangleJan02 u.spinRealityImage v.spinRealityImage w.spinRealityImage:=by
  intro i j p
  exact congrArg (fun q=>⟨p.1,⟨p.2.1,q⟩⟩) (hS (i.1,p.1) (j.1,p.2.1) p.2.2)
theorem spinRealityAverage(hS:ActualPhysicalShapeTriangleJan02 u v w):
    ActualPhysicalShapeTriangleJan02 u.spinRealityAverage v.spinRealityAverage w.spinRealityAverage:=
  scale (add hS (spinRealityImage hS)) (1/2) (1/2) (1/2)
end ActualPhysicalShapeTriangleJan02

namespace ActualPhysicalShapeTriangleJan02
variable {N M:ℕ+}{R:Type}
variable {S1 S2 S3:ActualCountableColorPath (SpinSite N) (SpinSite M) R}
variable {s12:ActualOldColorPathLiftIso432 S1 S2}{s23:ActualOldColorPathLiftIso432 S2 S3}
variable {s13:ActualOldColorPathLiftIso432 S1 S3}
theorem AF(hS:ActualPhysicalShapeTriangleJan02 s12 s23 s13)(a b c:ℂ):
    ActualPhysicalShapeTriangleJan02 (s12.AF a b) (s23.AF b c) (s13.AF a c):=by
  intro i j p
  cases i with
  | inl q=>rfl
  | inr q=>exact hS j q.val p
theorem AG(hS:ActualPhysicalShapeTriangleJan02 s12 s23 s13)(a b c:ℂ):
    ActualPhysicalShapeTriangleJan02 (s12.AG a b) (s23.AG b c) (s13.AG a c):=by
  intro i j p
  cases i with
  | inl q=>exact hS q.val j p
  | inr q=>rfl
variable {P1 P2 P3 B1 B2 B3:ActualCountableColorPath (SpinSite N) (SpinSite N) R}
variable {p12:ActualOldColorPathLiftIso432 P1 P2}{p23:ActualOldColorPathLiftIso432 P2 P3}
variable {p13:ActualOldColorPathLiftIso432 P1 P3}
variable {b12:ActualOldColorPathLiftIso432 B1 B2}{b23:ActualOldColorPathLiftIso432 B2 B3}
variable {b13:ActualOldColorPathLiftIso432 B1 B3}
variable {H1 H2 H3:ActualCountableColorPath (SpinSite M) (SpinSite M) R}
variable {h12:ActualOldColorPathLiftIso432 H1 H2}{h23:ActualOldColorPathLiftIso432 H2 H3}
variable {h13:ActualOldColorPathLiftIso432 H1 H3}
theorem stationaryC(hB:ActualPhysicalShapeTriangleJan02 b12 b23 b13)
    (hP:ActualPhysicalShapeTriangleJan02 p12 p23 p13):
    ActualPhysicalShapeTriangleJan02 (b12.stationaryC p12) (b23.stationaryC p23) (b13.stationaryC p13):=
  mul (mul (add (refl _) (scale hP (-1) (-1) (-1))) hB) hP
theorem gram(hS:ActualPhysicalShapeTriangleJan02 s12 s23 s13)
    (hP:ActualPhysicalShapeTriangleJan02 p12 p23 p13)
    (hB:ActualPhysicalShapeTriangleJan02 b12 b23 b13)
    (hH:ActualPhysicalShapeTriangleJan02 h12 h23 h13)(a b c:ℂ):
    ActualPhysicalShapeTriangleJan02 (s12.gram p12 b12 h12 a b)
      (s23.gram p23 b23 h23 b c) (s13.gram p13 b13 h13 a c):=
  add (mul (mul (mul (AF hS a b c) hB) hP)
    (adj (mul (AF hS (star a) (star b) (star c)) hB)))
    (mul (mul (AG hS a b c) (add (refl _) (scale hH (-1) (-1) (-1))))
      (adj (AG hS (star a) (star b) (star c))))
variable {A1 A2 A3:ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) R}
variable {a12:ActualOldColorPathLiftIso432 A1 A2}{a23:ActualOldColorPathLiftIso432 A2 A3}
variable {a13:ActualOldColorPathLiftIso432 A1 A3}
theorem compressionProduct(hS:ActualPhysicalShapeTriangleJan02 s12 s23 s13)
    (hP:ActualPhysicalShapeTriangleJan02 p12 p23 p13)
    (hB:ActualPhysicalShapeTriangleJan02 b12 b23 b13)
    (hH:ActualPhysicalShapeTriangleJan02 h12 h23 h13)
    (hA:ActualPhysicalShapeTriangleJan02 a12 a23 a13)(a b c ζ ξ τ:ℂ):
    ActualPhysicalShapeTriangleJan02 (s12.compressionProduct p12 b12 h12 a12 a b ζ ξ)
      (s23.compressionProduct p23 b23 h23 a23 b c ξ τ)
      (s13.compressionProduct p13 b13 h13 a13 a c ζ τ):=
  mul (add (gram hS hP hB hH a b c) (scale (refl _) (-ζ) (-ξ) (-τ))) hA
theorem KT(hS:ActualPhysicalShapeTriangleJan02 s12 s23 s13)
    (hP:ActualPhysicalShapeTriangleJan02 p12 p23 p13)
    (hB:ActualPhysicalShapeTriangleJan02 b12 b23 b13)
    (hH:ActualPhysicalShapeTriangleJan02 h12 h23 h13)
    (hA:ActualPhysicalShapeTriangleJan02 a12 a23 a13)(a b c:ℂ):
    ActualPhysicalShapeTriangleJan02 (s12.KT p12 b12 h12 a12 a b)
      (s23.KT p23 b23 h23 a23 b c) (s13.KT p13 b13 h13 a13 a c):=
  row (mul (mul hP (adj (mul (AF hS (star a) (star b) (star c)) hB))) hA)
    (mul (mul (add (refl _) (scale hH (-1) (-1) (-1)))
      (adj (AG hS (star a) (star b) (star c)))) hA)
end ActualPhysicalShapeTriangleJan02

open ActualPhysicalShapeTriangleJan02
variable {N:ℕ+}(hs:List ActualSmoothOccupiedStep)
variable (U1 U2 U3:Paper.GaugeField N)
variable (cut:Paper.Lattice N)(η K a:ℝ)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)

theorem actualOldHistoryUnsymSignTriangleJan02:
    ActualPhysicalShapeTriangleJan02
      (actualOldHistoryUnsymSignIso432 hs U1 U2 cut η K a r r stride)
      (actualOldHistoryUnsymSignIso432 hs U2 U3 cut η K a r r stride)
      (actualOldHistoryUnsymSignIso432 hs U1 U3 cut η K a r r stride):=by
  let T:=fun U V:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryBandTransportBank432 hs U cut r stride a)
        (actualOldHistoryBandTransportBank432 hs V cut r stride a))
  let E:=fun U V:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryBandErrorBank432 hs U cut η K r stride a)
        (actualOldHistoryBandErrorBank432 hs V cut η K r stride a))
  have hT:ActualPhysicalShapeTriangleJan02 (T U1 U2) (T U2 U3) (T U1 U3):=by intro i j p;rfl
  have hE:ActualPhysicalShapeTriangleJan02 (E U1 U2) (E U2 U3) (E U1 U3):=by intro i j p;rfl
  exact mul hT (series (fun n=>pow hE n) actualBandBinomialCoefficient actualBandBinomialCoefficient actualBandBinomialCoefficient)

theorem actualOldHistorySignedFullSignTriangleJan02(h:ActualStationaryHChannel):
    ActualPhysicalShapeTriangleJan02
      (actualOldHistorySignedFullSignSummandIso432 hs U1 U2 cut η K a r r stride h)
      (actualOldHistorySignedFullSignSummandIso432 hs U2 U3 cut η K a r r stride h)
      (actualOldHistorySignedFullSignSummandIso432 hs U1 U3 cut η K a r r stride h):=by
  let t:Paper.Lattice N:=0
  let c:=actualOldHistorySignedAxisParity432 h
  let hi:=actualOldHistoryUnsymSignTriangleJan02 hs (actualStationaryHPullField h t U1)
    (actualStationaryHPullField h t U2) (actualStationaryHPullField h t U3)
    (actualOldSignedPhysicalPulledCut432 h t cut) η K a (r∘actualStationaryHPositiveRead h t) stride
  exact scale (spinSpatial hi h t) c c c

theorem actualOldHistoryAxisFullSignTriangleJan02:
    ActualPhysicalShapeTriangleJan02
      (actualOldHistoryAxisFullSignAverageIso432 hs U1 U2 cut η K a r r stride)
      (actualOldHistoryAxisFullSignAverageIso432 hs U2 U3 cut η K a r r stride)
      (actualOldHistoryAxisFullSignAverageIso432 hs U1 U3 cut η K a r r stride):=by
  intro i j p
  exact congrArg (fun q=>⟨p.1,q⟩)
    (actualOldHistorySignedFullSignTriangleJan02 hs U1 U2 U3 cut η K a r stride p.1 i j p.2)

theorem actualOldHistorySymmetricProjectionTriangleJan02:
    ActualPhysicalShapeTriangleJan02
      (actualOldHistorySymmetricProjectionIso432 hs U1 U2 cut η K a r r stride)
      (actualOldHistorySymmetricProjectionIso432 hs U2 U3 cut η K a r r stride)
      (actualOldHistorySymmetricProjectionIso432 hs U1 U3 cut η K a r r stride):=by
  let h:=actualOldHistoryAxisFullSignTriangleJan02 hs U1 U2 U3 cut η K a r stride
  exact scale (add (refl _) (spinRealityAverage (scale (add h (adj h)) (1/2) (1/2) (1/2))))
    (1/2) (1/2) (1/2)

section Corrected
variable {M:ℕ+}(s:ActualSmoothOccupiedStep)
variable (X1 X2 X3 F1 F2 F3:Paper.GaugeField N)(W1 W2 W3:Paper.GaugeField M)
variable (cutC:Paper.Lattice M)
variable (rF:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (G1 G2 G3:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (g12:ActualOldColorPathLiftIso432 G1 G2)(g23:ActualOldColorPathLiftIso432 G2 G3)
variable (g13:ActualOldColorPathLiftIso432 G1 G3)
variable (hG:ActualPhysicalShapeTriangleJan02 g12 g23 g13)
local notation "ProdIso" X Y F G W V A B g z ζ=>actualCorrectedSymCurrentProductIsoJan02
  hs s X Y F G W V cut cutC η K a r r rF rF rC rC A B g z z ζ ζ
local notation "ResIso" X Y F G W V A B g z ζ=>actualCorrectedSymCompressionResidualBetweenIsoJan02
  hs s X Y F G W V cut cutC η K a r r rF rF rC rC A B g z z ζ ζ
local notation "InvIso" X Y F G W V A B g z ζ=>actualCorrectedSymCompressionResolventBetweenIsoJan02
  hs s X Y F G W V cut cutC η K a r r rF rF rC rC A B g z z ζ ζ
local notation "KTIso" X Y F G W V A B g z=>actualCorrectedSymKTBetweenIsoJan02
  hs s X Y F G W V cut cutC η K a r r rF rF rC rC A B g z z
local notation "ParticleIso" X Y F G W V A B g z=>actualCorrectedSymParticleBetweenIsoJan02
  hs s X Y F G W V cut cutC η K a r r rF rF rC rC A B g z z
local notation "HoleIso" X Y F G W V A B g z=>actualCorrectedSymHoleBetweenIsoJan02
  hs s X Y F G W V cut cutC η K a r r rF rF rC rC A B g z z
local notation "SIso" X Y=>(⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
  ActualOldColorPathLiftIso432 (actualOldHistoryCurrentS432 s X cut a r)
    (actualOldHistoryCurrentS432 s Y cut a r))
local notation "AIso" X Y ζ=>(⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
  ActualOldColorPathLiftIso432 (actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ X cut r a)
    (actualOldHistoryCellCorrectorBank432 hs s ζ Y cut r a))
theorem actualCorrectedSymProductTriangleJan02(z ζ:ℂ):
    ActualPhysicalShapeTriangleJan02
      (ProdIso X1 X2 F1 F2 W1 W2 G1 G2 g12 z ζ)
      (ProdIso X2 X3 F2 F3 W2 W3 G2 G3 g23 z ζ)
      (ProdIso X1 X3 F1 F3 W1 W3 G1 G3 g13 z ζ):=by
  have hS:ActualPhysicalShapeTriangleJan02 (SIso X1 X2) (SIso X2 X3) (SIso X1 X3):=by intro i j p;rfl
  have hA:ActualPhysicalShapeTriangleJan02 (AIso X1 X2 ζ) (AIso X2 X3 ζ) (AIso X1 X3 ζ):=by intro i j p;rfl
  have hP:=actualOldHistorySymmetricProjectionTriangleJan02 hs F1 F2 F3 cut η K a rF 1
  have hH:=actualOldHistorySymmetricProjectionTriangleJan02 (hs++[s]) W1 W2 W3 cutC η K a rC s.L
  unfold actualCorrectedSymCurrentProductIsoJan02
  exact compressionProduct hS hP (add (refl _) (stationaryC hG hP)) hH hA z z z ζ ζ ζ

theorem actualCorrectedSymResidualTriangleJan02(z ζ:ℂ):
    ActualPhysicalShapeTriangleJan02
      (ResIso X1 X2 F1 F2 W1 W2 G1 G2 g12 z ζ)
      (ResIso X2 X3 F2 F3 W2 W3 G2 G3 g23 z ζ)
      (ResIso X1 X3 F1 F3 W1 W3 G1 G3 g13 z ζ):=
  actualCorrectedSymProductTriangleJan02 hs cut η K a r s X1 X2 X3 F1 F2 F3 W1 W2 W3 cutC rF rC
    G1 G2 G3 g12 g23 g13 hG z ζ

theorem actualCorrectedSymResolventTriangleJan02(z ζ:ℂ):
    ActualPhysicalShapeTriangleJan02
      (InvIso X1 X2 F1 F2 W1 W2 G1 G2 g12 z ζ)
      (InvIso X2 X3 F2 F3 W2 W3 G2 G3 g23 z ζ)
      (InvIso X1 X3 F1 F3 W1 W3 G1 G3 g13 z ζ):=by
  have hA:ActualPhysicalShapeTriangleJan02 (AIso X1 X2 ζ) (AIso X2 X3 ζ) (AIso X1 X3 ζ):=by intro i j p;rfl
  have hE:=actualCorrectedSymResidualTriangleJan02 hs cut η K a r s X1 X2 X3 F1 F2 F3 W1 W2 W3 cutC rF rC
    G1 G2 G3 g12 g23 g13 hG z ζ
  exact mul hA (series (fun n=>pow hE n) (fun _=>1) (fun _=>1) (fun _=>1))

theorem actualCorrectedSymKTTriangleJan02(z:ℂ):
    ActualPhysicalShapeTriangleJan02
      (KTIso X1 X2 F1 F2 W1 W2 G1 G2 g12 z)
      (KTIso X2 X3 F2 F3 W2 W3 G2 G3 g23 z)
      (KTIso X1 X3 F1 F3 W1 W3 G1 G3 g13 z):=by
  have hS:ActualPhysicalShapeTriangleJan02 (SIso X1 X2) (SIso X2 X3) (SIso X1 X3):=by intro i j p;rfl
  have hP:=actualOldHistorySymmetricProjectionTriangleJan02 hs F1 F2 F3 cut η K a rF 1
  have hH:=actualOldHistorySymmetricProjectionTriangleJan02 (hs++[s]) W1 W2 W3 cutC η K a rC s.L
  have hA:=actualCorrectedSymResolventTriangleJan02 hs cut η K a r s X1 X2 X3 F1 F2 F3 W1 W2 W3 cutC rF rC
    G1 G2 G3 g12 g23 g13 hG z 0
  exact KT hS hP (add (refl _) (stationaryC hG hP)) hH hA z z z

theorem actualCorrectedSymParticleTriangleJan02(z:ℂ):
    ActualPhysicalShapeTriangleJan02
      (ParticleIso X1 X2 F1 F2 W1 W2 G1 G2 g12 z)
      (ParticleIso X2 X3 F2 F3 W2 W3 G2 G3 g23 z)
      (ParticleIso X1 X3 F1 F3 W1 W3 G1 G3 g13 z):=by
  have hS:ActualPhysicalShapeTriangleJan02 (SIso X1 X2) (SIso X2 X3) (SIso X1 X3):=by intro i j p;rfl
  have hKT:=actualCorrectedSymKTTriangleJan02 hs cut η K a r s X1 X2 X3 F1 F2 F3 W1 W2 W3 cutC rF rC
    G1 G2 G3 g12 g23 g13 hG z
  exact mul (right hKT) (AF hS z z z)

theorem actualCorrectedSymHoleTriangleJan02(z:ℂ):
    ActualPhysicalShapeTriangleJan02
      (HoleIso X1 X2 F1 F2 W1 W2 G1 G2 g12 z)
      (HoleIso X2 X3 F2 F3 W2 W3 G2 G3 g23 z)
      (HoleIso X1 X3 F1 F3 W1 W3 G1 G3 g13 z):=by
  have hS:ActualPhysicalShapeTriangleJan02 (SIso X1 X2) (SIso X2 X3) (SIso X1 X3):=by intro i j p;rfl
  have hP:=actualOldHistorySymmetricProjectionTriangleJan02 hs F1 F2 F3 cut η K a rF 1
  have hH:=actualOldHistorySymmetricProjectionTriangleJan02 (hs++[s]) W1 W2 W3 cutC η K a rC s.L
  have hKT:=actualCorrectedSymKTTriangleJan02 hs cut η K a r s X1 X2 X3 F1 F2 F3 W1 W2 W3 cutC rF rC
    G1 G2 G3 g12 g23 g13 hG z
  exact mul (mul (mul (add (refl _) (stationaryC hG hP)) (left hKT)) (AG hS z z z)) hH
variable (O1 O2 O3:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
variable (o12:ActualOldColorPathLiftIso432 O1 O2)(o23:ActualOldColorPathLiftIso432 O2 O3)
variable (o13:ActualOldColorPathLiftIso432 O1 O3)
variable (hO:ActualPhysicalShapeTriangleJan02 o12 o23 o13)
local notation "GraphIso" X Y F G W V A B g O P o z=>actualCorrectedSymGraphBetweenIsoJan02
  hs s X Y F G W V cut cutC η K a r rF rC A B O P g o z z
theorem actualCorrectedSymGraphTriangleJan02(z:ℂ):
    ActualPhysicalShapeTriangleJan02
      (GraphIso X1 X2 F1 F2 W1 W2 G1 G2 g12 O1 O2 o12 z)
      (GraphIso X2 X3 F2 F3 W2 W3 G2 G3 g23 O2 O3 o23 z)
      (GraphIso X1 X3 F1 F3 W1 W3 G1 G3 g13 O1 O3 o13 z):=by
  have hS:ActualPhysicalShapeTriangleJan02 (SIso X1 X2) (SIso X2 X3) (SIso X1 X3):=by intro i j p;rfl
  have hH:=actualOldHistorySymmetricProjectionTriangleJan02 (hs++[s]) W1 W2 W3 cutC η K a rC s.L
  have hKT:=actualCorrectedSymKTTriangleJan02 hs cut η K a r s X1 X2 X3 F1 F2 F3 W1 W2 W3 cutC rF rC
    G1 G2 G3 g12 g23 g13 hG z
  exact add (scale (mul (mul (right hKT) (AG hS z z z)) hH) (-1) (-1) (-1))
    (scale (stationaryC hO hH) (-1) (-1) (-1))
end Corrected

end
end Step17Source.Occupied.Marked
