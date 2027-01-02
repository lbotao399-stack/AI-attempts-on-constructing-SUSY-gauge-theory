/- Insert after TraceFixedRoleAgree and regional fine helpers.
Original full numerical raw D/SL, irrespective of grade or
short/failed status. The actual selected raw path list is in
its original master key, not just the short direct path list.
All current scalar/gauge constants stay fixed. Source-only. -/
theorem actualExplicitMasterTracePostReadLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (hNames:Function.Injective regionNames)(k:Key)(hk:k∈σ.members)
    (t:Read)(ht:t∈actualOldSelectedPostRoleReads432 DMn SLMn rGraphMaster rScalarMaster (postKey k)):
    agreeBetweenσ anchor σ z z' t:=by
  apply actualExplicitMasterTraceFixedRoleAgreeJan02 anchor σ ls z z' h k hk t
  let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
  have hp:=(Finset.mem_filter.mp (actualExplicitMasterLocalRepresentativeMemJan02 anchor σ ls)).2.1
  have hv:=actualExplicitMasterGlobalBranchValidJan02 p hp
  have hm:actualOldProvenancePhysicalMatch432 WMaster (ga p) (gc p) (gd p):=by
    unfold actualExplicitTrueGlobalMasterRecordJan02 actualExplicitCompleteGlobalBranchJan02 at hp
    split at hp
    · exact hp.2
    · exact False.elim hp
  rw [actualExplicitMasterTraceCompleteReadEqJan02 p k hv hm hNames]
  unfold actualExplicitMasterTraceCompleteReadJan02
  simp [ht]

local notation "HgraphBetweenσ" anchor σ z z'=>actualExplicitMeasuredSymmetricGraphRead m prior
  ((Aσ anchor σ).rawNative z) ((Aσ anchor σ).rawNative z')
  (Vsσ anchor σ z) (Vsσ anchor σ z') Us Us assigned F0 d0 χ
  raw repaired assignment colRead incoming coarse
  (fun e b hb=>List.mem_append_right _ hb)
  (hRawBetweenσ anchor σ z z') (hRepairBetweenσ anchor σ z z') (hRepairBetweenσ anchor σ z z') (fun _ _=>rfl) ω
local notation "HCLBetweenσ" anchor σ z z'=>actualExplicitMeasuredSymmetricContourRead m prior
  ((Aσ anchor σ).rawNative z) ((Aσ anchor σ).rawNative z')
  (Vsσ anchor σ z) (Vsσ anchor σ z') Us Us assigned F0 d0 χ
  raw repaired assignment colRead incoming coarse
  (fun e b hb=>List.mem_append_right _ hb)
  (hRawBetweenσ anchor σ z z') (hRepairBetweenσ anchor σ z z') (hRepairBetweenσ anchor σ z z') (fun _ _=>rfl) ω

theorem actualExplicitMasterClassGraphTriangleJan02(anchor:Key)(σ:Signature)
    (z z':(Aσ anchor σ).used→ℝ):
    ∀i j p,(HgraphBetweenσ anchor σ z z').shape i j
      ((Hgraphσ anchor σ z).shape i j p)=(Hgraphσ anchor σ z').shape i j p:=
  actualExplicitMeasuredSymmetricGraphTriangleJan02 m prior
    ((Aσ anchor σ).rawNative 0) ((Aσ anchor σ).rawNative z) ((Aσ anchor σ).rawNative z')
    (Vsσ anchor σ 0) (Vsσ anchor σ z) (Vsσ anchor σ z') Us Us Us
    assigned F0 d0 χ raw repaired assignment colRead incoming coarse
    (fun e b hb=>List.mem_append_right _ hb)
    (hRawσ anchor σ z) (hRepairσ anchor σ z) (hRepairσ anchor σ z) (fun _ _=>rfl)
    (hRawBetweenσ anchor σ z z') (hRepairBetweenσ anchor σ z z') (hRepairBetweenσ anchor σ z z') (fun _ _=>rfl)
    (hRawσ anchor σ z') (hRepairσ anchor σ z') (hRepairσ anchor σ z') (fun _ _=>rfl) ω

theorem actualExplicitMasterClassContourTriangleJan02(anchor:Key)(σ:Signature)
    (z z':(Aσ anchor σ).used→ℝ):
    ∀i j p,(HCLBetweenσ anchor σ z z').atZero.shape i j
      ((HCLσ anchor σ z).atZero.shape i j p)=(HCLσ anchor σ z').atZero.shape i j p:=
  actualExplicitMeasuredSymmetricContourTriangleJan02 m prior
    ((Aσ anchor σ).rawNative 0) ((Aσ anchor σ).rawNative z) ((Aσ anchor σ).rawNative z')
    (Vsσ anchor σ 0) (Vsσ anchor σ z) (Vsσ anchor σ z') Us Us Us
    assigned F0 d0 χ raw repaired assignment colRead incoming coarse
    (fun e b hb=>List.mem_append_right _ hb)
    (hRawσ anchor σ z) (hRepairσ anchor σ z) (hRepairσ anchor σ z) (fun _ _=>rfl)
    (hRawBetweenσ anchor σ z z') (hRepairBetweenσ anchor σ z z') (hRepairBetweenσ anchor σ z z') (fun _ _=>rfl)
    (hRawσ anchor σ z') (hRepairσ anchor σ z') (hRepairσ anchor σ z') (fun _ _=>rfl) ω

theorem actualExplicitMasterTracePostGraphRawLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (hNames:Function.Injective regionNames)(k:Key)(hk:k∈σ.members)
    (i j:NS)(p:DMn.shape.Path i j)(hkey:postKey k=some (.inl ⟨i,j,p⟩)):
    (actualExplicitMasterClassPostGraphRawJan02 anchor σ).coeff z i j p=
      (actualExplicitMasterClassPostGraphRawJan02 anchor σ).coeff z' i j p:=by
  let a:=actualOldNativeAuthorCoarseSlot432 M C.cutC i
  let b:=actualOldNativeAuthorCoarseSlot432 M C.cutC j
  let H:=actualExplicitMasterBetweenFiniteReadJan02 (Mgraphσ anchor σ)
    (Hgraphσ anchor σ z) keepG masterSlot masterSlot
    (Hgraphσ anchor σ z') (HgraphBetweenσ anchor σ z z')
    (actualExplicitMasterClassGraphTriangleJan02 anchor σ z z')
  change _=_
  apply H.coeff a b p
  intro t ht
  apply actualExplicitMasterTracePostReadLocalJan02 anchor σ ls z z' h hNames k hk t
  rw [hkey]
  change t∈DM0.reads a b p++_
  apply List.mem_append.mpr
  left
  -- Read list at physical z is the immutable original master
  -- read list; neither the arbitrary Unit coefficient nor
  -- the zero chart's numerical coefficient is used.
  exact ((actualOldResolvedColorChartReads432
    (actualExplicitMasterComposedReadJan02 (Mgraphσ anchor σ) (Hgraphσ anchor σ z))
      keepG masterSlot masterSlot a b p).symm ▸ ht)

/-- The exact old-own scalar field reads are the same actual
stored fine link as the current centered field with its original
fixed shift. The earlier compatible decoder supplies equality. -/
theorem actualExplicitMasterOldOwnFineLocalJan02(anchor:Key)(σ:Signature)
    (z z':(Aσ anchor σ).used→ℝ)(e:ActualStationaryLink N)
    (h:∀t∈oldRead e,agreeBetweenσ anchor σ z z' t):
    oldFσ anchor σ z e=oldFσ anchor σ z' e:=by
  unfold oldFσ
  rw [correctedOldOwnScalarFieldEq,correctedOldOwnScalarFieldEq]
  apply actualExplicitMasterClassRegionalFineLocalJan02 anchor σ z z'
  rw [←correctedOldOwnScalarReadEq]
  exact h

/-- Actual paired root log difference, same wave and actual
raw/flat root label. The base-retained path may be moved by
the self map; both fills nevertheless derive from exactly
the same inverse-self anchor. The true physical triangle
commutes on that anchor. -/
theorem actualExplicitMasterTracePostLogLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (hNames:Function.Injective regionNames)(k:Key)(hk:k∈σ.members)
    (i:NS)(p:LogM.Path (actualOldNativeAuthorCoarseSlot432 M C.cutC i)
      (actualOldNativeAuthorCoarseSlot432 M C.cutC i))
    (hkey:postKey k=some (.inr ⟨i,.inl (.inl (.inl (.inr p)))⟩)):
    (Logσ anchor σ z).coef _ _ (LogShapeσ anchor σ z _ _ p)=
      (Logσ anchor σ z').coef _ _ (LogShapeσ anchor σ z' _ _ p):=by
  let a:=actualOldNativeAuthorCoarseSlot432 M C.cutC i
  let p0:=actualExplicitMasterClassLogBaseShapeJan02 anchor σ a a p
  let root:=p0.val.val.1
  let r0:=((HCLσ anchor σ 0).atZero.shape root root).symm p0.val.val.2
  let rz:=(HCLσ anchor σ z).atZero.shape root root r0
  let rw:=(HCLσ anchor σ z').atZero.shape root root r0
  have ht:(HCLBetweenσ anchor σ z z').atZero.shape root root rz=rw:=
    actualExplicitMasterClassContourTriangleJan02 anchor σ z z' root root r0
  have hz:∀t∈((Bσ anchor σ z).contour.bank 0).reads root root rz,
      agreeBetweenσ anchor σ z z' t:=by
    intro t ht'
    apply actualExplicitMasterTracePostReadLocalJan02 anchor σ ls z z' h hNames k hk t
    rw [hkey]
    change t∈SLmasterReads a a (.inl (.inl (.inl (.inr p))))
    have hr:=actualExplicitMasterClassScalarReadsJan02 anchor σ z a a (.inl (.inl (.inl (.inr p))))
    rw [←hr]
    -- Exact selected root path of z is H(z) of inverse-self
    -- applied to p0. Its original raw registry is the first
    -- appended block, before the paired flat root registry.
    exact List.mem_append.mpr (Or.inl ht')
  have hp:=actualExplicitMeasuredSymmetricRootLogReadEq m prior
    ((Aσ anchor σ).rawNative z) ((Aσ anchor σ).rawNative z')
    (Vsσ anchor σ z) (Vsσ anchor σ z') Us Us assigned F0 d0 χ
    raw repaired assignment colRead incoming coarse
    (fun e b hb=>List.mem_append_right _ hb)
    (hRawBetweenσ anchor σ z z') (hRepairBetweenσ anchor σ z z')
    (hRepairBetweenσ anchor σ z z') (fun _ _=>rfl) ω lo hi root rz hz
  rw [ht] at hp
  exact hp

/-- Fixed physical coarse field makes R_out, J_out and raw
Scl exactly unchanged. Incoming I uses the same old-own
centered Fsigma. Regional closed I carries BOTH signed
endpoint reads. Only the genuine matched contour log requires
its paired actual shape square. -/
theorem actualExplicitMasterTracePostScalarRawLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (hNames:Function.Injective regionNames)(k:Key)(hk:k∈σ.members)
    (i:NS)(p:SLMn.shape.Path i i)(hkey:postKey k=some (.inr ⟨i,p⟩)):
    (actualExplicitMasterClassPostScalarRawJan02 anchor σ).coeff z i i p=
      (actualExplicitMasterClassPostScalarRawJan02 anchor σ).coeff z' i i p:=by
  let a:=actualOldNativeAuthorCoarseSlot432 M C.cutC i
  have hreads:∀t∈SLreadsσ anchor σ z a a (SLshapeσ anchor σ z a a p),
      agreeBetweenσ anchor σ z z' t:=by
    rw [actualExplicitMasterClassScalarReadsJan02]
    intro t ht
    apply actualExplicitMasterTracePostReadLocalJan02 anchor σ ls z z' h hNames k hk t
    rw [hkey]
    exact ht
  unfold actualExplicitMasterClassPostScalarRawJan02 actualExplicitMasterClassPhysicalScalarJan02
    actualOldNativeCoarseHeldPath432
  rcases p with p|p
  · rcases p with (((p|p)|p)|p)|p
    · rfl
    · rfl
    · exact actualExplicitMasterTracePostLogLocalJan02 anchor σ ls z z' h hNames k hk i p hkey
    · rfl
    · -- incoming actual old-own parent, same true R/J label
      apply congrArg (-(1:ℂ)* ·)
      exact actualExplicitIScalarCoeffReplayJan02 (oldFσ anchor σ z) (oldFσ anchor σ z') oldRead
        (actualExplicitMasterOldOwnFineLocalJan02 anchor σ z z') Rin keepRi keepJi C.cutF 1 C.a
        C.gaugeHs priorScalar.σ _ _ p.2 hreads
  · exact actualRegionalScalarCoeffReplayJan02 Rin keepRi keepJi C.a C.gaugeHs priorScalar.σ
      C.spinStep C.cutF C.cutC (Fcσ anchor σ z) (Fcσ anchor σ z')
      (Vscσ anchor σ z) (Vscσ anchor σ z') regionOf rFc rVsc query
      (actualExplicitMasterClassRegionalFineLocalJan02 anchor σ z z')
      (actualExplicitMasterClassRegionalRepairLocalJan02 anchor σ z z') a a p hreads
