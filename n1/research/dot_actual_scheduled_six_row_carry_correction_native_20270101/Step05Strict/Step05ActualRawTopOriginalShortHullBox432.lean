import Step05ActualRawTopLiftedFaceCubeReads432

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851
variable {n:ℕ}[NeZero n]

/-- Actual original short common rectangular hull in integer
cover coordinates. The radius is the one chosen to contain the
real numerical, selector and comparison/proof-fill roster. -/
def rawTopShortHullBox432(R:ℕ):Finset LiftVector:=
  (Finset.univ:Finset (Fin 4→Fin (2*R+1))).image
    (fun a=>fun μ=>(a μ).val-(R:ℤ))

theorem rawTopShortHullBoxMem432(R:ℕ)(v:LiftVector):
    v∈rawTopShortHullBox432 R↔∀μ:Fin 4, |v μ|≤(R:ℤ):=by
  classical
  constructor
  · intro h μ
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
    have hlt:((a μ).val:ℤ)<(2*R+1:ℕ):=by exact_mod_cast (a μ).isLt
    change |((a μ).val:ℤ)-(R:ℤ)|≤(R:ℤ)
    rw [abs_le]
    constructor <;> omega
  · intro h
    let a:Fin 4→Fin (2*R+1):=fun μ=>
      ⟨(v μ+(R:ℤ)).toNat,by
        have hμ:=abs_le.mp (h μ)
        omega⟩
    refine Finset.mem_image.mpr ⟨a,Finset.mem_univ _,?_⟩
    funext μ
    have hμ:=abs_le.mp (h μ)
    have hp:0≤v μ+(R:ℤ):=by omega
    change (((v μ+(R:ℤ)).toNat:ℕ):ℤ)-(R:ℤ)=v μ
    rw [Int.toNat_of_nonneg hp]
    ring

theorem rawTopShortHullWidth432(R:ℕ)(hp:2*R<n):
    ∀v∈rawTopShortHullBox432 R,∀w∈rawTopShortHullBox432 R,∀j:Fin 4,
      |v j-w j|<(n:ℤ):=by
  intro v hv w hw j
  have hv':=abs_le.mp ((rawTopShortHullBoxMem432 R v).mp hv j)
  have hw':=abs_le.mp ((rawTopShortHullBoxMem432 R w).mp hw j)
  have hp':(2*R:ℤ)<(n:ℤ):=by exact_mod_cast hp
  rw [abs_lt]
  constructor <;> omega

/-- Original actual short common hull from literal complete
lifted stored reads and true endpoint radius receipt. All
native geometry produced, no arbitrary local path map. -/
def rawTopShortHullReadRoster432(o:Site n)(R:ℕ)(hp:2*R<n)
    (E:Finset RawTopLiftedStored432)
    (hCover:∀e∈E,∀μ:Fin 4, |e.1 μ|≤(R:ℤ) ∧
      |(e.1+actualRawTopLiftUnit432 e.2) μ|≤(R:ℤ)):
    ActualRawTopAxialReadRoster432 o (E.image (rawTopStoredPhysical432 o)):=
  actualRawTopAxialFromHull432 o (rawTopShortHullBox432 R) _
    (rawTopLiftedReadsFromRoster432 o (rawTopShortHullBox432 R) E
      ((rawTopShortHullBoxMem432 R 0).mpr (by simp))
      (rawTopShortHullWidth432 R hp)
      (fun e he=>⟨(rawTopShortHullBoxMem432 R e.1).mpr
          (fun μ=>(hCover e he μ).1),
        (rawTopShortHullBoxMem432 R _).mpr (fun μ=>(hCover e he μ).2)⟩))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopShortHullBoxMem432
#print axioms Step17Source.Occupied.Marked.rawTopShortHullReadRoster432
