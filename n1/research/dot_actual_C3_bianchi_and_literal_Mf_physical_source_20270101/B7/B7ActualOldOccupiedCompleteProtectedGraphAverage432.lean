import B7ActualOldOccupiedGlobalProtectedAverage432

/-! Complete actual graph transformed protected channel
consumer on one actual A and original RHS located field.
All channel numeric register entries come from one complete
actual orbit data source and its true shared symmetric remote
decision, before global finite H projection. True geometric
orbit-key/source mapping and full read support remain typed.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
noncomputable section
variable {N M:ℕ+}{Read I R Key:Type}[Fintype I][DecidableEq I][Fintype R]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K arate:ℝ)
variable (rX rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualOldHistoryPhysicalStationary432 N)(Gout:ActualOldHistoryPhysicalStationary432 M)
variable (V:Config M.val)(Vs:(A.used→ℝ)→Config N.val)(Us:Config M.val)
variable (d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)(ω0:ℂ)
local notation "p"=>actualOldOccupiedPostSameRHSLocated432 A s cutF cutC Vs Us d0 χ forest
local notation "tf" h=>actualOldOccupiedFineRootTranslation432 (N:=N) s (0:Paper.Lattice M) h
local notation "tc" h=>actualOldProtectedPostRootTranslation432 (0:Paper.Lattice M) h
local notation "raw"=>actualNativeFieldToPaper N cutF (A.rawNative 0)
local notation "pH" h=>actualOldOccupiedPullLocated432 s (0:Paper.Lattice M) h (p 0)
local notation "B" h=>actualOldOccupiedHeldCenteredRead432 hs s η K arate
  (rX∘actualStationaryHPositiveRead h (tf h))
  (rVs∘actualStationaryHPositiveRead h (tf h))
  (rC∘actualStationaryHPositiveRead h (tc h)) Gin Gout raw (pH h) ω0

variable (Q:ActualOldOccupiedPostOrbitRegister432 N M Key)
/-- Actual physical undirected geometric root/path orbit key
of every original pulled-channel graph path. This must
come from true whole-site/path label registration. No
numerical coefficients or changed fields enter this map. -/
variable (key:∀h i j,(B h).graph.Path i j→Key)
variable (χout:ℝ→ℝ)(rout tIn:ℝ)(χhard:Link N.val→ℝ→ℝ)

def actualOldOccupiedCompleteProtectedGraphChannel432
    (z:A.used→ℝ)(h:ActualStationaryHChannel)(ω:ℂ):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualOldOccupiedPulledGraphProtectedBank432 A hs s cutF cutC η K arate
    rX rVs rC Gin Gout V p 0 h ω0 χout rout tIn
    (fun e r=>χhard (actualOldOccupiedSignedRootFineStored432 s cutF 0 h e) r)
    (fun i j q=>actualOldOccupiedPostOrbitNumeric432 Q h (key h i j q))
    (fun _=>rfl) (fun _=>rfl) ω z

/-- Literal complete global H projection of the true
same-chart numerical protected graph channels. Distinct
new outer protection average, no second stationary H/
reality or sign projection. Original one fixed-stage
physical A and same original RHS repaired Vs/Us. -/
def actualOldOccupiedCompleteProtectedGraphAverage432
    (z:A.used→ℝ)(ω:ℂ):ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualOldOccupiedGlobalProtectedGraphAverage432
    (actualOldOccupiedCompleteProtectedGraphChannel432 A hs s cutF cutC η K arate rX rVs rC
      Gin Gout V Vs Us d0 χ forest ω0 Q key χout rout tIn χhard z) ω

/-- Exact fixed structural shape across actual one-Used
draws. Each pulled protected channel uses its fixed base
path; physical lift/read/weight remain unchanged. This
does not assert numerical coefficient equality. The
complete extra physical profile/orbit metadata is kept
separately and attached before graph. -/
def actualOldOccupiedCompleteProtectedGraphIdentity432(ω:ℂ):
    ActualHeldPhysicalPathIdentity
      (fun z=>actualOldOccupiedCompleteProtectedGraphAverage432 A hs s cutF cutC η K arate
        rX rVs rC Gin Gout V Vs Us d0 χ forest ω0 Q key χout rout tIn χhard z ω) 0 where
  shape _ _ _:=Equiv.refl _
  lift _ _ _ _:=rfl
  reads _ _ _ _:=rfl
  weight _ _ _ _:=rfl

end
end Step17Source.Occupied.Marked
