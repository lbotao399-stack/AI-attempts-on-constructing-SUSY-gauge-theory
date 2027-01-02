import ActualFirstPermittedOrderedPrefixUltra432
import ActualFirstPermittedCellAtlasUltra432

/-! Literal injective local cover rectangle on the actual physical
fine torus. The scalar potential is defined by a true canonical
lift, extended arbitrarily (zero) outside that rectangle. Exact
physical endpoints and unit step displacement are used. This is
not a global gradient projection or replacement of toron modes. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathEdit948
variable {K:ℕ+}
local instance : NeZero K.val:=⟨K.ne_zero⟩
local instance : BEq Step := instBEqOfDecidableEq

/-- Physical cover translation, retaining signed integer coordinates
before its authorized reduction to the actual periodic lattice. -/
def actualPhysicalCoverPoint432 (root:Paper.Lattice K)(d:LiftVector):Paper.Lattice K:=
  fun μ=>root μ+(d μ:ZMod K.val)

abbrev ActualPhysicalCoverRectLift432 (R:ℕ):Type:=
  {d:LiftVector // ∀μ,|d μ|≤(R:ℤ)}

/-- Exact injectivity of the bounded actual cover rectangle; true
physical side larger than twice the coordinate radius is essential. -/
theorem actualPhysicalCoverRect_injective432 (root:Paper.Lattice K)(R:ℕ)
    (hside:2*R<K.val):
    Function.Injective (fun d:ActualPhysicalCoverRectLift432 R=>
      actualPhysicalCoverPoint432 root d.val):=by
  intro a b h
  apply Subtype.ext
  funext μ
  have hh:(a.val μ:ZMod K.val)=(b.val μ:ZMod K.val):=
    add_left_cancel (congrFun h μ)
  have hdiv:(K.val:ℤ)∣a.val μ-b.val μ:=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hh.symm
  have ha:=abs_le.mp (a.property μ)
  have hb:=abs_le.mp (b.property μ)
  have hsideZ:(2:ℤ)*(R:ℤ)<K.val:=by exact_mod_cast hside
  have hz:a.val μ-b.val μ=0:=by
    by_cases hp:0≤a.val μ-b.val μ
    · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hp (by omega) hdiv
    · have hn:0≤-(a.val μ-b.val μ):=by omega
      have ht:-(a.val μ-b.val μ)<(K.val:ℤ):=by omega
      have hzero:=Int.eq_zero_of_dvd_of_nonneg_of_lt hn ht (dvd_neg.mpr hdiv)
      omega
  exact sub_eq_zero.mp hz

/-- Every actual path signed coordinate net has magnitude bounded
by its own literal retained length. This bounds all swap prefixes
in the physical rectangle, including repeated visits. -/
theorem actualSignedNet_abs_le_length432 (p:List Step)(μ:Fin 4):
    |signedNet p μ|≤(p.length:ℤ):=by
  unfold signedNet
  have hp:(p.count (.inl μ):ℤ)≤p.length:=by exact_mod_cast List.count_le_length
  have hn:(p.count (.inr μ):ℤ)≤p.length:=by exact_mod_cast List.count_le_length
  rw [abs_le]
  constructor <;> omega

/-- One true signed step on the actual physical torus is addition
of its original signed unit lift. -/
theorem actualPhysicalCoverPoint_step432 (root:Paper.Lattice K)(d:LiftVector)(s:Step):
    actualPhysicalCoverPoint432 root (fun μ=>d μ+actualSignedStepLift432 s μ)=
      actualOccupiedPaperEnd (actualPhysicalCoverPoint432 root d) s:=by
  funext μ
  rcases s with i|i <;> by_cases h:μ=i <;>
    simp [actualPhysicalCoverPoint432,actualOccupiedPaperEnd,actualSignedStepLift432,
      Paper.unitStep,Pi.single_apply,Int.cast_add,Pi.add_apply,Pi.sub_apply,h] <;> ring

/-- Exact actual signed route endpoint equals its full signed net
reduced into the real torus, not an inferred shortest representative. -/
theorem actualPhysicalRouteEndCover432 (root:Paper.Lattice K)(p:List Step):
    actualOccupiedPaperRouteEnd root p=
      actualPhysicalCoverPoint432 root (signedNet p):=by
  induction p generalizing root with
  | nil=>funext μ; simp [actualOccupiedPaperRouteEnd,actualPhysicalCoverPoint432,signedNet]
  | cons s p ih=>
    have hs:∀μ,signedNet [s] μ=actualSignedStepLift432 s μ:=by
      intro μ
      rw [←actualCanonicalRouteUnitStep432 s,canonicalRoute_net]
    have hnet:∀μ,signedNet (s::p) μ=actualSignedStepLift432 s μ+signedNet p μ:=by
      intro μ
      have h:=signedNet_append [s] p μ
      rw [hs] at h
      exact h
    rw [actualOccupiedPaperRouteEnd,ih]
    have hroot:actualOccupiedPaperEnd root s=
        actualPhysicalCoverPoint432 root (actualSignedStepLift432 s):=by
      have h:=actualPhysicalCoverPoint_step432 root 0 s
      have hz:actualPhysicalCoverPoint432 root 0=root:=by
        funext j; simp [actualPhysicalCoverPoint432]
      rw [hz] at h
      simp only [Pi.zero_apply,zero_add] at h
      exact h.symm
    rw [hroot]
    funext μ
    simp [actualPhysicalCoverPoint432,hnet,Int.cast_add] <;> ring

theorem actualPhysicalCanonicalEndCover432 (root:Paper.Lattice K)(d:LiftVector):
    actualOccupiedPaperRouteEnd root (canonicalRoute d)=actualPhysicalCoverPoint432 root d:=by
  rw [actualPhysicalRouteEndCover432]
  congr 1
  funext μ
  exact canonicalRoute_net d μ


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalRouteEndCover432
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
variable (N M:ℕ+) (L:ℕ)

/-- Actual chosen ordinary MID tree tag: one original coordinate
order per genuine final output block, not one tag per region or
one new sampled path per numerical derivative. -/
abbrev ActualPermittedMIDTreeTag432 := Paper.Lattice M→FrameOrder

def actualPermittedMIDTreeCellRoute432
    (tag:ActualPermittedMIDTreeTag432 M)(u:Paper.Lattice M)
    (r:ActualMIDCellOffset432 L):List Step:=
  actualOrderedLiftRoute (tag u)
    (fun j=>(r j).val-(((L-1)/2:ℕ):ℤ))

def actualPermittedMIDTreeRoot432 (cutN:Paper.Lattice N)(x:Paper.Lattice N):
    Paper.Lattice N:=
  actualFirstMIDRootGrid432 N M L cutN (actualMIDCellParent432 N M L cutN x)

def actualPermittedMIDTreeRoute432 (hL:0<L)(cutN:Paper.Lattice N)
    (tag:ActualPermittedMIDTreeTag432 M)(x:Paper.Lattice N):List Step:=
  actualPermittedMIDTreeCellRoute432 M L tag (actualMIDCellParent432 N M L cutN x)
    (actualMIDCellOffset432 N L hL cutN x)

/-- Exact true physical root endpoint of this chosen MID route. -/
theorem actualPermittedMIDTreeRouteEnd432 (hL:0<L)(hNM:N.val=L*M.val)
    (cutN:Paper.Lattice N)(tag:ActualPermittedMIDTreeTag432 M)(x:Paper.Lattice N):
    actualOccupiedPaperRouteEnd (actualPermittedMIDTreeRoot432 N M L cutN x)
      (actualPermittedMIDTreeRoute432 N M L hL cutN tag x)=x:=by
  calc
    _=actualMIDCellEncode432 N M L cutN (actualMIDCellParent432 N M L cutN x) (actualMIDCellOffset432 N L hL cutN x):=by
      rw [actualPhysicalRouteEndCover432]
      unfold actualPermittedMIDTreeRoot432 actualPermittedMIDTreeRoute432 actualPermittedMIDTreeCellRoute432
      funext j
      simp only [actualPhysicalCoverPoint432,actualMIDCellEncode432,actualOrderedLiftNet,Pi.add_apply,Int.cast_sub,Int.cast_natCast]
    _=x:=actualMIDCellDecodeEncode432 N M L hL hNM cutN x

/-- The actual coordinate-order prefix has a true centered
offset within the same physical final cell, not merely reduced
modular endpoint. Thus every prefix is the actual generated
root path of its endpoint. -/
theorem actualPermittedMIDTreePrefix432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (tag:ActualPermittedMIDTreeTag432 M)(u:Paper.Lattice M)
    (r:ActualMIDCellOffset432 L)(k:ℕ):
    let p:=(actualPermittedMIDTreeCellRoute432 M L tag u r).take k
    let x:=actualOccupiedPaperRouteEnd (actualFirstMIDRootGrid432 N M L cutN u) p
    actualMIDCellParent432 N M L cutN x=u ∧
      actualPermittedMIDTreeRoute432 N M L hL cutN tag x=p:=by
  dsimp
  let z:LiftVector:=fun j=>(r j).val-(((L-1)/2:ℕ):ℤ)
  let p:=(actualOrderedLiftRoute (tag u) z).take k
  let c:ℕ:=(L-1)/2
  have hb(j:Fin 4):0≤signedNet p j+(c:ℤ) ∧ signedNet p j+(c:ℤ)<L:=by
    have h:=actualTreeOrderedPrefixBound432 (tag u) z j k
    have h0:0≤(r j).val:=Nat.zero_le _
    have h1:=(r j).isLt
    have hc:c<L:=by dsimp [c]; omega
    change min 0 ((r j).val-(c:ℤ))≤signedNet p j ∧ signedNet p j≤max 0 ((r j).val-(c:ℤ)) at h
    omega
  let r':ActualMIDCellOffset432 L:=fun j=>⟨(signedNet p j+(c:ℤ)).toNat,by
    have h:=hb j
    omega⟩
  have hr(j:Fin 4):((r' j).val:ℤ)-c=signedNet p j:=by
    have h:=hb j
    dsimp [r']
    rw [Int.toNat_of_nonneg h.1]
    ring
  have he:actualOccupiedPaperRouteEnd (actualFirstMIDRootGrid432 N M L cutN u) p=
      actualMIDCellEncode432 N M L cutN u r':=by
    rw [actualPhysicalRouteEndCover432]
    funext j
    simp [actualPhysicalCoverPoint432,actualMIDCellEncode432,←hr] <;> push_cast <;> ring
  change actualMIDCellParent432 N M L cutN
      (actualOccupiedPaperRouteEnd (actualFirstMIDRootGrid432 N M L cutN u) p)=u ∧ _
  rw [he,actualMIDCellParentEncode432 N M L hL hNM]
  refine ⟨rfl,?_⟩
  unfold actualPermittedMIDTreeRoute432 actualPermittedMIDTreeCellRoute432
  rw [he,actualMIDCellParentEncode432 N M L hL hNM,actualMIDCellOffsetEncode432 N M L hL hNM]
  change actualOrderedLiftRoute (tag u) (fun j=>((r' j).val:ℤ)-c)=p
  simp_rw [hr]
  exact actualTreeOrderedPrefixRestore432 (tag u) z k

/-- The generated MID family fixes every actual prescribed root;
its path at that root is empty. -/
theorem actualPermittedMIDTreeOnRoot432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (tag:ActualPermittedMIDTreeTag432 M)(u:Paper.Lattice M):
    actualPermittedMIDTreeRoot432 N M L cutN
      (actualFirstMIDRootGrid432 N M L cutN u)=actualFirstMIDRootGrid432 N M L cutN u ∧
    actualPermittedMIDTreeRoute432 N M L hL cutN tag
      (actualFirstMIDRootGrid432 N M L cutN u)=[]:=by
  rw [←actualMIDCellEncodeCenter432 N M L hL cutN u]
  unfold actualPermittedMIDTreeRoot432 actualPermittedMIDTreeRoute432
  rw [actualMIDCellParentEncode432 N M L hL hNM,
    actualMIDCellOffsetEncode432 N M L hL hNM]
  constructor
  · exact (actualMIDCellEncodeCenter432 N M L hL cutN u).symm
  · simp [actualPermittedMIDTreeCellRoute432,actualMIDCellCenter432,
      actualOrderedLiftRoute,axisRoute]

/-- Whole generated MID route prefix at a decoded arbitrary site. -/
theorem actualPermittedMIDTreeWholePrefix432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (tag:ActualPermittedMIDTreeTag432 M)(x:Paper.Lattice N)(k:ℕ):
    let p:=(actualPermittedMIDTreeRoute432 N M L hL cutN tag x).take k
    let y:=actualOccupiedPaperRouteEnd (actualPermittedMIDTreeRoot432 N M L cutN x) p
    actualPermittedMIDTreeRoot432 N M L cutN y=
      actualPermittedMIDTreeRoot432 N M L cutN x ∧
    actualPermittedMIDTreeRoute432 N M L hL cutN tag y=p:=by
  have h:=actualPermittedMIDTreePrefix432 N M L hL hNM cutN tag
    (actualMIDCellParent432 N M L cutN x) (actualMIDCellOffset432 N L hL cutN x) k
  dsimp [actualPermittedMIDTreeRoute432,actualPermittedMIDTreeRoot432] at *
  exact ⟨congrArg (actualFirstMIDRootGrid432 N M L cutN) h.1,h.2⟩

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualPermittedMIDTreeRouteEnd432
#print axioms Step17Source.Occupied.HardTwo.actualPermittedMIDTreePrefix432
#print axioms Step17Source.Occupied.HardTwo.actualPermittedMIDTreeOnRoot432
#print axioms Step17Source.Occupied.HardTwo.actualPermittedMIDTreeWholePrefix432
