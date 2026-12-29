import XuGap.ActualNativeRepairBadFacePrice948
import XuGap.ActualNativeRepairProjectedPadding948

/-! Literal primary §10.1 and §11.1 sector seed types on the two
physical grids: original fine positive plaquette, coarse positive
noise bond, and actual output flag site. The parent is the nearest
central cell (odd block ratio). Full incident sites are retained. -/
namespace XuGap.ActualU03TypedSeedRoster948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeRepairBadFacePrice948
open XuGap.ActualStationaryAPOriginalSite948
open XuGap.ActualFiniteSU2OverlapU01 (advance)
local notation "PSite" => XuGap.ActualFiniteSU2OverlapU01.Site
variable {L n:ℕ} [NeZero n] [NeZero (L*n)]
noncomputable section

abbrev NoiseBond (n:ℕ):=PSite n×Fin 4

abbrev TypedSeed (L n:ℕ):=FlagFace (L*n) ⊕ (NoiseBond n ⊕ Site n)

-- Actual §10.1 cell coordinates: center of each odd L block at L y.
def physicalCell (x:Site (L*n)):Site n:=
  fun i=>(((((x i).val+(L-1)/2)/L:ℕ)):ZMod n)

def noiseIncident (e:NoiseBond n):Finset (Site n):=
  {originalSite e.1,originalSite (advance e.1 e.2)}

def seedSites : TypedSeed L n→Finset (Site n)
  | .inl p=>(flagVertices p).image (physicalCell (L:=L) (n:=n))
  | .inr (.inl e)=>noiseIncident e
  | .inr (.inr x)=>{x}

def typedSeeds (Sf:Finset (FlagFace (L*n)))(Sn:Finset (NoiseBond n))
    (Dout:Finset (Site n)):Finset (TypedSeed L n):=by
  classical
  exact (Sf.image (fun p=>(Sum.inl p:TypedSeed L n))) ∪
    (Sn.image (fun e=>(Sum.inr (Sum.inl e):TypedSeed L n))) ∪
    (Dout.image (fun x=>(Sum.inr (Sum.inr x):TypedSeed L n)))

def seedHalo (b:ℕ)(a:TypedSeed L n):Finset (Site n):=
  padded (500*b) (seedSites a)

omit [NeZero n] [NeZero (L*n)] in theorem fine_seed_mem (Sf:Finset (FlagFace (L*n)))(Sn:Finset (NoiseBond n))
    (Dout:Finset (Site n))(p:FlagFace (L*n))(hp:p∈Sf):
    Sum.inl p∈typedSeeds Sf Sn Dout:=by
  classical
  unfold typedSeeds
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun p=>(Sum.inl p:TypedSeed L n)) hp))

omit [NeZero n] [NeZero (L*n)] in theorem noise_seed_mem (Sf:Finset (FlagFace (L*n)))(Sn:Finset (NoiseBond n))
    (Dout:Finset (Site n))(e:NoiseBond n)(he:e∈Sn):
    Sum.inr (Sum.inl e)∈typedSeeds Sf Sn Dout:=by
  classical
  unfold typedSeeds
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun e=>(Sum.inr (Sum.inl e):TypedSeed L n)) he))

omit [NeZero n] [NeZero (L*n)] in theorem output_seed_mem (Sf:Finset (FlagFace (L*n)))(Sn:Finset (NoiseBond n))
    (Dout:Finset (Site n))(x:Site n)(hx:x∈Dout):
    Sum.inr (Sum.inr x)∈typedSeeds Sf Sn Dout:=by
  classical
  unfold typedSeeds
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x=>(Sum.inr (Sum.inr x):TypedSeed L n)) hx)

theorem fine_incidence_parent (p:FlagFace (L*n))(x:Site (L*n))(hx:x∈flagVertices p):
    physicalCell (L:=L) (n:=n) x∈seedSites (Sum.inl p:TypedSeed L n):=by
  exact Finset.mem_image_of_mem _ hx

theorem actual_seed_site_in_halo (b:ℕ)(a:TypedSeed L n)(x:Site n)(hx:x∈seedSites a):
    x∈seedHalo b a:=actual_padding_self (500*b) _ _ hx

theorem actual_output_site_in_halo (b:ℕ)(x:Site n):
    x∈seedHalo b (Sum.inr (Sum.inr x):TypedSeed L n):=by
  apply actual_seed_site_in_halo
  simp [seedSites]

end
end XuGap.ActualU03TypedSeedRoster948

#print axioms XuGap.ActualU03TypedSeedRoster948.fine_seed_mem
#print axioms XuGap.ActualU03TypedSeedRoster948.noise_seed_mem
#print axioms XuGap.ActualU03TypedSeedRoster948.output_seed_mem
#print axioms XuGap.ActualU03TypedSeedRoster948.fine_incidence_parent
#print axioms XuGap.ActualU03TypedSeedRoster948.actual_output_site_in_halo
