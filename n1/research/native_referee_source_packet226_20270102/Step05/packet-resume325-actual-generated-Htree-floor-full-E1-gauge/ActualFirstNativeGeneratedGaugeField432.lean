import ActualFirstNativeSignedQ1GaugeUltra432
import ActualFirstNativeSignedCenterRootsUltra432
import ActualFirstPermittedGeneratedNativePrefix432

/-! Actual permitted generated tree gauge representative of an arbitrary
raw physical cochain (including the same constructed local affine
field). Original full E1, with its 384 signed protected D rows, is
unchanged because every signed true center is a fixed literal root. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualNativeGroupedPathPrice851
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstNativeGeneratedGaugeField432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (A:ActualFirstNativePotential432 (N*2).val):ActualFirstNativePotential432 (N*2).val:=
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    A-actualFirstNativeColorGradient432 N (fun c=>actualFirstNativeTreeLinearGaugePotential432 F (fun e=>A (e,c)))

theorem actualFirstNativeGeneratedGaugeTreeZero432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (A:ActualFirstNativePotential432 (N*2).val):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    ∀x e,e∈actualRouteReads (F.root x) (F.route x)→∀c,
      actualFirstNativeGeneratedGaugeField432 N M L hL hNM cutF cutN hardTag midTag A (e,c)=0:=by
  let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
  dsimp only
  intro x e he c
  exact actualFirstNativeTreeLinearGaugeFix432 F
    (actualFirstPermittedGeneratedNativePrefix432 N M L hL hNM cutF cutN hardTag midTag)
    (fun e=>A (e,c)) x e he

theorem actualFirstNativeGeneratedGaugeE1Read432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (κ:ℝ)(A:ActualFirstNativePotential432 (N*2).val)(B:ActualFirstNativePotential432 M.val):
    actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ
      (actualFirstNativeGeneratedGaugeField432 N M L hL hNM cutF cutN hardTag midTag A) B=
    actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A B:=by
  let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
  let φ:=fun c:Fin 3=>actualFirstNativeTreeLinearGaugePotential432 F (fun e=>A (e,c))
  funext r
  rcases r with p|p
  · change curl ((fun e=>A (e,p.2))-gradient (φ p.2)) p.1.1 (orderedFaceAxis p.1.2 0) (orderedFaceAxis p.1.2 1)=_
    exact actualFirstNativeTreeLinearGaugeCurl432 F (fun e=>A (e,p.2)) p.1.1 _ _
  · have hφ(y:Site M.val):φ p.2.2
      (actualFirstNativeHardRoot432 N cutF cutN (actualOldNativeSignedPhysicalSite432 p.1 (fineCenter L hL hNM y)))=0:=
      actualFirstNativeTreeLinearGaugeRoot432 F (fun e=>A (e,p.2.2)) _
        (actualFirstNativeGeneratedSignedRootFixed432 N M L hL hNM cutF cutN hardTag midTag p.1 y)
    have h:=actualFirstNativeSignedQ1GaugeSubtract432 N M L J hL hNM cutF cutN S φ A p.1 p.2.1 p.2.2 hφ
    change _*(actualFirstNativeSignedCoarsePotential432 M p.1 B p.2-
      actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S p.1 (A-actualFirstNativeColorGradient432 N φ) p.2.1 p.2.2)=_
    rw [h]
    rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeGeneratedGaugeTreeZero432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeGeneratedGaugeE1Read432
