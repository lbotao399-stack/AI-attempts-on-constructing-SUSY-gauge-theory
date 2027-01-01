import Step05ActualFirstGeneratedAncillaryCounts432
import OriginalActualWeightedAnnularNative851

/-! First physical annular face/bond labels and exact owner H200
row counts. Fine raw gauge face fiber has (2L)^4, not MID L^4.
Color/curvature rows and channel weights are not multiplied again. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOwnerAncillaryCount851
  XuGap.ActualSeedOwnerCardinality851 XuGap.ActualSelectedEnergyRoster851
  XuGap.ActualInnerUnionReserve851 XuGap.ActualCompulsoryOwnerFinal851
  XuGap.ActualOwnerEnergyBinding851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.NativeSchwartz
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
variable (o:originalFullSeedComponent851 sites r)

theorem actualFirstH200OwnerBall432 (hr:0≤r)(b:ℕ)(hb:500*r≤(b:ℝ))
    (x:NativeSite M.val)(hx:nativeFullH200Mask sites r o x=true):
    x∈actualOwnerBallUnion sites r o b:=by
  classical
  simp only [nativeFullH200Mask,ownerH200,decide_eq_true_eq] at hx
  obtain ⟨s,hs,y,hy,hxy⟩:=hx
  have hdist:dist y x≤(b:ℝ):=by
    rw [dist_comm]
    linarith
  change (nativeSupDist y x:ℝ)≤(b:ℝ) at hdist
  have hn:nativeSupDist y x≤b:=by exact_mod_cast hdist
  exact Finset.mem_biUnion.mpr ⟨s,(nativeOwnerMembership sites r o s).mpr hs,
    Finset.mem_biUnion.mpr ⟨y,hy,distInBall b y x hn⟩⟩

def actualFirstRawFaceFiberEmbedding432 (hL:0<L)(hNM:N.val=L*M.val):
    Face (N*2)↪NativeSite M.val×(Fin 4→Fin (2*L))×(Fin 4×Fin 4) where
  toFun e:=(compoundNativeParent N M L cutN e.1,
    actualFirstOwnerRawResidueFin432 N L cutN hL e.1,e.2)
  inj' :=by
    intro x y h
    have hp:=congrArg Prod.fst h
    have hr:=congrArg (fun a=>a.2.1) h
    have ha:=congrArg (fun a=>a.2.2) h
    have hpair:actualFirstOwnerRawLinkFiberEmbedding432 N M L cutN hL hNM
        (x.1,x.2.1)=actualFirstOwnerRawLinkFiberEmbedding432 N M L cutN hL hNM
        (y.1,y.2.1):=by
      apply Prod.ext
      · exact hp
      · apply Prod.ext
        · exact hr
        · exact congrArg Prod.fst ha
    exact Prod.ext (congrArg Prod.fst
      ((actualFirstOwnerRawLinkFiberEmbedding432 N M L cutN hL hNM).injective hpair)) ha

theorem actualFirstRawFaceFiberCount432 (hL:0<L)(hNM:N.val=L*M.val)
    (S:Finset (NativeSite M.val))(E:Finset (Face (N*2)))
    (hE:∀e∈E,compoundNativeParent N M L cutN e.1∈S):
    E.card≤S.card*((2*L)^4*16):=by
  classical
  let emb:=actualFirstRawFaceFiberEmbedding432 N M L cutN hL hNM
  have hs:E.map emb⊆S.product (Finset.univ:Finset ((Fin 4→Fin (2*L))×(Fin 4×Fin 4))):=by
    intro x hx
    obtain ⟨e,he,rfl⟩:=Finset.mem_map.mp hx
    exact Finset.mem_product.mpr ⟨hE e he,Finset.mem_univ _⟩
  calc
    _=(E.map emb).card:=(Finset.card_map emb).symm
    _≤_:=Finset.card_le_card hs
    _=_:=by norm_num [Fintype.card_prod,Fintype.card_pi]

theorem actualFirstAnnularFineLabelsCount432
    {F:Type}[Fintype F](lab:F↪Face (N*2))(hL:0<L)(hNM:N.val=L*M.val)
    (hr:0≤r)(b:ℕ)(hb:500*r≤(b:ℝ))(hi:∀s,(sites s).card≤4):
    (rawOwned (outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o))
      (fun p=>compoundNativeParent N M L cutN (lab p).1)).card≤
      (4*(2*b+1)^4*((2*L)^4*16))*nativeOwnerCount sites r o:=by
  classical
  let E:=rawOwned (outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o))
    (fun p=>compoundNativeParent N M L cutN (lab p).1)
  have hE:∀p∈E,nativeFullH200Mask sites r o (compoundNativeParent N M L cutN (lab p).1)=true:=by
    intro p hp
    have hp':= (Finset.mem_filter.mp hp).2
    exact (Bool.and_eq_true_iff.mp hp').1
  have hc:=actualFirstRawFaceFiberCount432 N M L cutN hL hNM
    (actualOwnerBallUnion sites r o b) (E.map lab) (by
      intro e he
      obtain ⟨p,hp,rfl⟩:=Finset.mem_map.mp he
      exact actualFirstH200OwnerBall432 M sites r o hr b hb _ (hE p hp))
  rw [Finset.card_map] at hc
  exact hc.trans ((Nat.mul_le_mul_right ((2*L)^4*16)
    (actualOwnerBallUnionCount sites r o b 4 hi)).trans_eq (by ring))

theorem actualFirstAnnularOutputLabelsCount432
    {Q K:Type}[Fintype Q][Fintype K][DecidableEq K]
    (lab:Q↪NativeSite M.val×K)(hr:0≤r)(b:ℕ)(hb:500*r≤(b:ℝ))
    (hi:∀s,(sites s).card≤4):
    (rawOwned (outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o))
      (fun p=>(lab p).1)).card≤
      (4*(2*b+1)^4*Fintype.card K)*nativeOwnerCount sites r o:=by
  classical
  let E:=rawOwned (outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o))
    (fun p=>(lab p).1)
  have hs:E.map lab⊆(actualOwnerBallUnion sites r o b).product (Finset.univ:Finset K):=by
    intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_map.mp hq
    have h: nativeFullH200Mask sites r o (lab p).1=true:=
      (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hp).2).1
    exact Finset.mem_product.mpr
      ⟨actualFirstH200OwnerBall432 M sites r o hr b hb _ h,Finset.mem_univ _⟩
  have hc:E.card≤(actualOwnerBallUnion sites r o b).card*Fintype.card K:=by
    simpa using Finset.card_le_card hs
  exact hc.trans ((Nat.mul_le_mul_right (Fintype.card K)
    (actualOwnerBallUnionCount sites r o b 4 hi)).trans_eq (by ring))

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstAnnularFineLabelsCount432
#print axioms Step17Source.Occupied.HardTwo.actualFirstAnnularOutputLabelsCount432
