import OriginalActualRepairMarkComponents851

/-! Literal Repair1 graph at q=2k+20: complete positive owner and
negative neighboring mark tests determine the entire owner, without
reading remote raw sites. Ambient walk is proved equivalent to actual
dependent native marked graph, not a different assigned owner. -/
namespace XuGap.ActualRepairMarkHaloLocality851
open ActualFiniteSU2OverlapU01 ActualNativeFaceSelectorBall851
 ActualRepairMarkComponents851 ActualStoredFaceSelectorPrice851 ActualU1GaugeAdmissionU01
 ActualGeneratedSeedGeometry851 ActualReplicaParent851 ActualNativeH2OwnerJoin851 ActualNativeOwnerFineCount851
noncomputable section
variable {n:ℕ}[NeZero n]

def ambientAdj (U:Config n)(t:ℝ)(k:ℕ)(a b:NativeSite n):Prop:=
  a∈markSites U t ∧ b∈markSites U t ∧ a≠b ∧ nativeSupDist a b≤2*k+20

abbrev ambientReach (U:Config n)(t:ℝ)(k:ℕ)(a b:NativeSite n):Prop:=
  Relation.ReflTransGen (ambientAdj U t k) a b

theorem nativeReachAmbient (U:Config n)(t:ℝ)(k:ℕ)(x y:Mark U t)
    (h:(repairMarkGraph U t k).Reachable x y):ambientReach U t k x.val y.val:=by
  have hh:=((repairMarkGraph U t k).reachable_iff_reflTransGen x y).mp h
  induction hh with
  | refl=>exact .refl
  | @tail b c hwalk hadj ih=>
    exact .tail (ih (((repairMarkGraph U t k).reachable_iff_reflTransGen x b).mpr hwalk))
      ⟨b.property,c.property,fun he=>hadj.1 (Subtype.ext he),hadj.2⟩

theorem ambientReachNative (U:Config n)(t:ℝ)(k:ℕ)(x:Mark U t)(y:NativeSite n)
    (h:ambientReach U t k x.val y):
    ∃z:Mark U t,z.val=y ∧ (repairMarkGraph U t k).Reachable x z:=by
  induction h with
  | refl=>exact ⟨x,rfl,.refl _⟩
  | @tail b c hwalk hadj ih=>
    obtain ⟨z,hz,hr⟩:=ih
    let w:Mark U t:=⟨c,hadj.2.1⟩
    refine ⟨w,rfl,hr.trans ?_⟩
    apply SimpleGraph.Adj.reachable
    refine ⟨?_,?_⟩
    · intro e
      apply hadj.2.2.1
      exact hz.symm.trans (congrArg Subtype.val e)
    · simpa [hz,w] using hadj.2.2.2

def actualOwnerHalo (U:Config n)(t:ℝ)(k:ℕ)(x y:NativeSite n):Prop:=
  ∃z,ambientReach U t k x z ∧ nativeSupDist z y≤2*k+20

theorem reachMark (U:Config n)(t:ℝ)(k:ℕ)(x y:NativeSite n)
    (hx:x∈markSites U t)(h:ambientReach U t k x y):y∈markSites U t:=by
  induction h with
  | refl=>exact hx
  | tail _ hadj _=>exact hadj.2.1

theorem actualHaloReachEq (U V:Config n)(t:ℝ)(k:ℕ)(x:NativeSite n)
    (hx:x∈markSites U t)
    (h:∀z,actualOwnerHalo U t k x z→(z∈markSites U t ↔ z∈markSites V t))
    (y:NativeSite n):
    ambientReach U t k x y ↔ ambientReach V t k x y:=by
  constructor
  · intro hy
    induction hy with
    | refl=>exact .refl
    | @tail b c hwalk hadj ih=>
      have ha:actualOwnerHalo U t k x b:=⟨b,hwalk,by rw [nativeSupSelf];omega⟩
      have hb:actualOwnerHalo U t k x c:=⟨b,hwalk,hadj.2.2.2⟩
      exact .tail ih ⟨(h b ha).mp hadj.1,(h c hb).mp hadj.2.1,hadj.2.2⟩
  · intro hy
    induction hy with
    | refl=>exact .refl
    | @tail b c hwalk hadj ih=>
      have ha:=reachMark U t k x b hx ih
      have hb:actualOwnerHalo U t k x c:=⟨b,ih,hadj.2.2.2⟩
      exact .tail ih ⟨ha,(h c hb).mpr hadj.2.1,hadj.2.2⟩

theorem actualNativeOwnerSetSame (U V:Config n)(t:ℝ)(k:ℕ)(x:Mark U t)
    (h:∀z,actualOwnerHalo U t k x.val z→(z∈markSites U t ↔ z∈markSites V t))
    (x':Mark V t)(hx:x'.val=x.val)(y:NativeSite n):
    (∃z:Mark U t,z.val=y ∧ owner U t k x=owner U t k z) ↔
      (∃z:Mark V t,z.val=y ∧ owner V t k x'=owner V t k z):=by
  constructor
  · rintro ⟨z,rfl,hz⟩
    have ha:=nativeReachAmbient U t k x z (SimpleGraph.ConnectedComponent.eq.mp hz)
    have hb:ambientReach V t k x'.val z.val:=by
      rw [hx]
      exact (actualHaloReachEq U V t k x.val x.property h z.val).mp ha
    obtain ⟨w,hw,hr⟩:=ambientReachNative V t k x' z.val hb
    exact ⟨w,hw,SimpleGraph.ConnectedComponent.eq.mpr hr⟩
  · rintro ⟨z,rfl,hz⟩
    have ha:=nativeReachAmbient V t k x' z (SimpleGraph.ConnectedComponent.eq.mp hz)
    rw [hx] at ha
    have hb:ambientReach U t k x.val z.val:=(actualHaloReachEq U V t k x.val x.property h z.val).mpr ha
    obtain ⟨w,hw,hr⟩:=ambientReachNative U t k x z.val hb
    exact ⟨w,hw,SimpleGraph.ConnectedComponent.eq.mpr hr⟩

def rawFaceReads (p:StoredFace (n:=n)):Finset (Link n):=
  {(p.1,p.2.1),(advance p.1 p.2.1,p.2.2),
    (advance p.1 p.2.2,p.2.1),(p.1,p.2.2)}

theorem actualRLocal (U V:Config n)(p:StoredFace (n:=n))
    (h:∀e∈rawFaceReads p,U e=V e):actualR U p=actualR V p:=by
  classical
  have h1:=h (p.1,p.2.1) (by simp [rawFaceReads])
  have h2:=h (advance p.1 p.2.1,p.2.2) (by simp [rawFaceReads])
  have h3:=h (advance p.1 p.2.2,p.2.1) (by simp [rawFaceReads])
  have h4:=h (p.1,p.2.2) (by simp [rawFaceReads])
  unfold actualR plaquetteGroup
  simp only [h1,h2,h3,h4]

theorem markStatusFromReads (U V:Config n)(t:ℝ)(z:NativeSite n)
    (h:∀p:StoredFace (n:=n),z∈markVertices p→∀e∈rawFaceReads p,U e=V e):
    z∈markSites U t ↔ z∈markSites V t:=by
  classical
  unfold markSites
  constructor
  · intro hz
    obtain ⟨p,hp,hm⟩:=Finset.mem_biUnion.mp hz
    have hh:actualR U p=actualR V p:=actualRLocal U V p (h p hm)
    have hp':p.2.1≠p.2.2 ∧ t<actualR U p:=(Finset.mem_filter.mp hp).2
    refine Finset.mem_biUnion.mpr ⟨p,?_,hm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p,hp'.1,by rw [←hh]; exact hp'.2⟩
  · intro hz
    obtain ⟨p,hp,hm⟩:=Finset.mem_biUnion.mp hz
    have hh:actualR U p=actualR V p:=actualRLocal U V p (h p hm)
    have hp':p.2.1≠p.2.2 ∧ t<actualR V p:=(Finset.mem_filter.mp hp).2
    refine Finset.mem_biUnion.mpr ⟨p,?_,hm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p,hp'.1,by rw [hh]; exact hp'.2⟩

theorem actualNativeOwnerSetFromRawHalo (U V:Config n)(t:ℝ)(k:ℕ)(x:Mark U t)
    (h:∀z,actualOwnerHalo U t k x.val z→
      ∀p:StoredFace (n:=n),z∈markVertices p→∀e∈rawFaceReads p,U e=V e)
    (x':Mark V t)(hx:x'.val=x.val)(y:NativeSite n):
    (∃z:Mark U t,z.val=y ∧ owner U t k x=owner U t k z) ↔
      (∃z:Mark V t,z.val=y ∧ owner V t k x'=owner V t k z):=
  actualNativeOwnerSetSame U V t k x
    (fun z hz=>markStatusFromReads U V t z (h z hz)) x' hx y


/-- If a window meets an actual mark, its whole window lies in the
adjacency halo of that owner. The empty branch reads only its window. -/
theorem windowPairDistance (k:ℕ)(x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4)
    (a b:NativeSite n)(ha:seenAtEdge k x j a)(hb:seenAtEdge k x j b):
    nativeSupDist a b≤2*k+20:=by
  have hd:=storedStepDist x j
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · have h:=nativeSupTriangle a (toNativeSite x) b
    rw [nativeSupSymm (toNativeSite x) b] at h
    omega
  · have h1:=nativeSupTriangle a (toNativeSite x) (toNativeSite (advance x j))
    have h2:=nativeSupTriangle a (toNativeSite (advance x j)) b
    rw [nativeSupSymm (toNativeSite (advance x j)) b] at h2
    omega
  · have h1:=nativeSupTriangle a (toNativeSite (advance x j)) (toNativeSite x)
    rw [nativeSupSymm (toNativeSite (advance x j)) (toNativeSite x)] at h1
    have h2:=nativeSupTriangle a (toNativeSite x) b
    rw [nativeSupSymm (toNativeSite x) b] at h2
    omega
  · have h:=nativeSupTriangle a (toNativeSite (advance x j)) b
    rw [nativeSupSymm (toNativeSite (advance x j)) b] at h
    omega

theorem seenWindowOwnerHalo (U:Config n)(t:ℝ)(k:ℕ)
    (x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4)(a:Mark U t)(z:NativeSite n)
    (ha:seenAtEdge k x j a.val)(hz:seenAtEdge k x j z):
    actualOwnerHalo U t k a.val z:=
  ⟨a.val,.refl,windowPairDistance k x j a.val z ha hz⟩

theorem actualWindowMarkFromRawHalo (U V:Config n)(t:ℝ)(k:ℕ)
    (x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4)(a:Mark U t)(ha:seenAtEdge k x j a.val)
    (h:∀z,actualOwnerHalo U t k a.val z→
      ∀p:StoredFace (n:=n),z∈markVertices p→∀e∈rawFaceReads p,U e=V e)
    (z:NativeSite n)(hz:seenAtEdge k x j z):
    z∈markSites U t ↔ z∈markSites V t:=
  markStatusFromReads U V t z (h z (seenWindowOwnerHalo U t k x j a z ha hz))

end
end XuGap.ActualRepairMarkHaloLocality851
#print axioms XuGap.ActualRepairMarkHaloLocality851.nativeReachAmbient
#print axioms XuGap.ActualRepairMarkHaloLocality851.ambientReachNative
#print axioms XuGap.ActualRepairMarkHaloLocality851.reachMark
#print axioms XuGap.ActualRepairMarkHaloLocality851.actualHaloReachEq
#print axioms XuGap.ActualRepairMarkHaloLocality851.actualNativeOwnerSetSame

#print axioms XuGap.ActualRepairMarkHaloLocality851.actualRLocal
#print axioms XuGap.ActualRepairMarkHaloLocality851.markStatusFromReads
#print axioms XuGap.ActualRepairMarkHaloLocality851.actualNativeOwnerSetFromRawHalo

#print axioms XuGap.ActualRepairMarkHaloLocality851.windowPairDistance
#print axioms XuGap.ActualRepairMarkHaloLocality851.seenWindowOwnerHalo
#print axioms XuGap.ActualRepairMarkHaloLocality851.actualWindowMarkFromRawHalo
