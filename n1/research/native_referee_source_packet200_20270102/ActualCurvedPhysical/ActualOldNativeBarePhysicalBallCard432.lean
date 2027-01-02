import ActualOldNativeBareCutHullLocalRecovered432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]
local notation "Physical" => XuGap.ActualFiniteSU2OverlapU01.Site n

theorem actualOldNativeBarePhysicalSiteInjective432:
    Function.Injective (toNativeSite (m:=n)):=by
  intro x y h
  have hc(i:Fin 4):coord x i=coord y i:=by
    apply Fin.ext
    have he:=congrArg ZMod.val (congrFun h i)
    simpa [toNativeSite,ZMod.val_natCast,Nat.mod_eq_of_lt (coord x i).isLt,Nat.mod_eq_of_lt (coord y i).isLt] using he
  rcases x with ⟨x0,x1,x2,x3⟩
  rcases y with ⟨y0,y1,y2,y3⟩
  have h0:x0=y0:=by simpa [coord] using hc 0
  have h1:x1=y1:=by simpa [coord] using hc 1
  have h2:x2=y2:=by simpa [coord] using hc 2
  have h3:x3=y3:=by simpa [coord] using hc 3
  simp [h0,h1,h2,h3]

theorem actualOldNativeBarePhysicalBallCard432(x:Physical)(r:ℕ):
    (Finset.univ.filter (fun y:Physical=>actualOldNativeBareBlockDist432 x y≤r)).card≤(2*r+1)^4:=by
  classical
  let s:=Finset.univ.filter fun y:Physical=>actualOldNativeBareBlockDist432 x y≤r
  have h:(s.image toNativeSite)⊆actualSiteBall r (toNativeSite x):=by
    intro z hz
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz
    have hd:actualOldNativeBareBlockDist432 x y≤r:=(Finset.mem_filter.mp hy).2
    obtain ⟨v,hv,hR⟩:=nativeSupSpec (toNativeSite x) (toNativeSite y)
    rw [←hv]
    exact shiftInBall r (toNativeSite x) v (fun i=>(hR i).trans (by exact_mod_cast hd))
  calc
    _=(s.image toNativeSite).card:=(Finset.card_image_of_injective _ actualOldNativeBarePhysicalSiteInjective432).symm
    _≤_ := (Finset.card_le_card h).trans (ballCard r (toNativeSite x))

theorem actualOldNativeBarePhysicalBallColCard432(y:Physical)(r:ℕ):
    (Finset.univ.filter (fun x:Physical=>actualOldNativeBareBlockDist432 x y≤r)).card≤(2*r+1)^4:=by
  have he:(Finset.univ.filter (fun x:Physical=>actualOldNativeBareBlockDist432 x y≤r))⊆
    (Finset.univ.filter (fun x:Physical=>actualOldNativeBareBlockDist432 y x≤r)):=by
    intro x hx
    have hxy:actualOldNativeBareBlockDist432 x y=actualOldNativeBareBlockDist432 y x:=
      actualOldNativeWeakSupSymm432 _ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy ▸ (Finset.mem_filter.mp hx).2⟩
  exact (Finset.card_le_card he).trans (actualOldNativeBarePhysicalBallCard432 y r)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBarePhysicalBallCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBarePhysicalBallColCard432
