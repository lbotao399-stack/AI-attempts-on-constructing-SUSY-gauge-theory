import ActualPortAuxPhysicalContact432

/-! Extend the separated auxiliary identity from generator words to
arbitrary polynomial spectators in their actual local Grassmann span.
This does not assert multiplicativity of the full Gaussian average. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}
variable [LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]

def actualPortAuxAwaySpanNative432 (x:Site N):Submodule ℂ (AuxG432 N) :=
  Submodule.span ℂ {Y | ∃ l:List (AuxTx432 N⊕AuxTx432 N),
    Y=actualPortAuxWord432 l ∧ actualPortAuxAvoidSite432 x l}

theorem actualPortAuxAvoidAppendNative432 (x:Site N)
    (l r:List (AuxTx432 N⊕AuxTx432 N))
    (hl:actualPortAuxAvoidSite432 x l)(hr:actualPortAuxAvoidSite432 x r):
    actualPortAuxAvoidSite432 x (l++r) := by
  intro k hk
  exact fun hm=> (List.mem_append.mp hm).elim (hl k hk) (hr k hk)

theorem actualPortAuxAwayOneNative432(x:Site N):1∈actualPortAuxAwaySpanNative432 x := by
  apply Submodule.subset_span
  exact ⟨[], by simp [actualPortAuxWord432], by intro k hk; simp⟩

theorem actualPortAuxAwayWordNative432(x:Site N)(l:List (AuxTx432 N⊕AuxTx432 N))
    (h:actualPortAuxAvoidSite432 x l):
    actualPortAuxWord432 l∈actualPortAuxAwaySpanNative432 x := Submodule.subset_span ⟨l,rfl,h⟩

theorem actualPortAuxAwayMulNative432(x:Site N)(L R:AuxG432 N)
    (hL:L∈actualPortAuxAwaySpanNative432 x)(hR:R∈actualPortAuxAwaySpanNative432 x):
    L*R∈actualPortAuxAwaySpanNative432 x := by
  unfold actualPortAuxAwaySpanNative432 at hL hR
  refine Submodule.span_induction (p:=fun l _=>l*R∈actualPortAuxAwaySpanNative432 x) ?_ (by simp)
    (fun a b _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha) hL
  rintro _ ⟨l,rfl,hl⟩
  refine Submodule.span_induction (p:=fun r _=>actualPortAuxWord432 l*r∈actualPortAuxAwaySpanNative432 x) ?_ (by simp)
    (fun a b _ _ ha hb=>by rw [mul_add];exact Submodule.add_mem _ ha hb)
    (fun c a _ ha=>by rw [mul_smul_comm];exact Submodule.smul_mem _ _ ha) hR
  rintro _ ⟨r,rfl,hr⟩
  rw [←actualPortAuxWordAppend432]
  exact actualPortAuxAwayWordNative432 x (l++r) (actualPortAuxAvoidAppendNative432 x l r hl hr)

/-- Bilinear extension in the arbitrary left and right spectator polynomials. -/
theorem actualPortAuxSpanReplaceNative432 (x:Site N)(C B:Op (AuxTx432 N))
    (X X':AuxG432 N)
    (h:∀ l r:List (AuxTx432 N⊕AuxTx432 N),actualPortAuxAvoidSite432 x (l++r)→
      actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 l*X*actualPortAuxWord432 r)=
      actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 l*X'*actualPortAuxWord432 r))
    (L R:AuxG432 N)(hL:L∈actualPortAuxAwaySpanNative432 x)(hR:R∈actualPortAuxAwaySpanNative432 x):
    actualPortAuxEvalNativeCore432 C B (L*X*R)=actualPortAuxEvalNativeCore432 C B (L*X'*R) := by
  unfold actualPortAuxAwaySpanNative432 at hL hR
  refine Submodule.span_induction (p:=fun l _=>actualPortAuxEvalNativeCore432 C B (l*X*R)=
    actualPortAuxEvalNativeCore432 C B (l*X'*R)) ?_ (by simp [actualPortAuxEvalNativeCore432])
    (fun a b _ _ ha hb=>by simp only [add_mul,actualPortAuxEvalAddNativeCore432,ha,hb])
    (fun c a _ ha=>by simp only [smul_mul_assoc,actualPortAuxEvalSmulNativeCore432,ha]) hL
  rintro _ ⟨l,rfl,hl⟩
  refine Submodule.span_induction (p:=fun r _=>actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 l*X*r)=
    actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 l*X'*r)) ?_ (by simp [actualPortAuxEvalNativeCore432])
    (fun a b _ _ ha hb=>by simp only [mul_add,actualPortAuxEvalAddNativeCore432,ha,hb])
    (fun c a _ ha=>by simp only [mul_smul_comm,actualPortAuxEvalSmulNativeCore432,ha]) hR
  rintro _ ⟨r,rfl,hr⟩
  exact h l r (actualPortAuxAvoidAppendNative432 x l r hl hr)

/-- A fixed left-to-right sequence of local polynomial replacements.
Only pairwise distinct sites and local span exclusions are used. -/
def actualPortAuxRawProductNative432 (w:List (Site N×AuxG432 N×AuxG432 N)):AuxG432 N :=
  (w.map fun e=>e.2.1).prod

def actualPortAuxCorrectedProductNative432 (w:List (Site N×AuxG432 N×AuxG432 N)):AuxG432 N :=
  (w.map fun e=>e.2.2).prod

theorem actualPortAuxRawProductAwayNative432 (x:Site N)
    (w:List (Site N×AuxG432 N×AuxG432 N))
    (h:∀ e∈w,e.2.1∈actualPortAuxAwaySpanNative432 x):
    actualPortAuxRawProductNative432 w∈actualPortAuxAwaySpanNative432 x := by
  induction w with
  | nil=>exact actualPortAuxAwayOneNative432 x
  | cons e w ih=>
    change e.2.1*actualPortAuxRawProductNative432 w∈_
    exact actualPortAuxAwayMulNative432 x _ _ (h e (by simp)) (ih (by intro e he; exact h e (by simp [he])))

theorem actualPortAuxWholeSeparatedNative432 (C B:Op (AuxTx432 N))
    (w:List (Site N×AuxG432 N×AuxG432 N))
    (hw:(w.map Prod.fst).Nodup)
    (hlocal:∀ e∈w,∀ L R:AuxG432 N,
      L∈actualPortAuxAwaySpanNative432 e.1→R∈actualPortAuxAwaySpanNative432 e.1→
      actualPortAuxEvalNativeCore432 C B (L*e.2.1*R)=actualPortAuxEvalNativeCore432 C B (L*e.2.2*R))
    (hcross:∀ e∈w,∀ f∈w,e.1≠f.1→
      f.2.1∈actualPortAuxAwaySpanNative432 e.1 ∧ f.2.2∈actualPortAuxAwaySpanNative432 e.1)
    (L:AuxG432 N)(hL:∀ e∈w,L∈actualPortAuxAwaySpanNative432 e.1):
    actualPortAuxEvalNativeCore432 C B (L*actualPortAuxRawProductNative432 w)=
      actualPortAuxEvalNativeCore432 C B (L*actualPortAuxCorrectedProductNative432 w) := by
  induction w generalizing L with
  | nil=>rfl
  | cons e w ih=>
    have hn : e.1∉w.map Prod.fst ∧ (w.map Prod.fst).Nodup:=by simpa using hw
    have hew:∀ f∈w,e.1≠f.1:=by
      intro f hf heq;apply hn.1;rw [heq];exact List.mem_map.mpr ⟨f,hf,rfl⟩
    have htail : actualPortAuxRawProductNative432 w∈actualPortAuxAwaySpanNative432 e.1 :=
      actualPortAuxRawProductAwayNative432 e.1 w fun f hf=>(hcross e (by simp) f (by simp [hf]) (hew f hf)).1
    have heL:=hL e (by simp)
    have hstep:=hlocal e (by simp) L (actualPortAuxRawProductNative432 w) heL htail
    have hnext:∀ f∈w,L*e.2.2∈actualPortAuxAwaySpanNative432 f.1:=by
      intro f hf
      apply actualPortAuxAwayMulNative432
      · exact hL f (by simp [hf])
      · exact (hcross f (by simp [hf]) e (by simp) (Ne.symm (hew f hf))).2
    have hi:=ih hn.2 (fun f hf=>hlocal f (by simp [hf]))
      (fun f hf g hg=>hcross f (by simp [hf]) g (by simp [hg])) (L*e.2.2) hnext
    change actualPortAuxEvalNativeCore432 C B (L*(e.2.1*actualPortAuxRawProductNative432 w))=
      actualPortAuxEvalNativeCore432 C B (L*(e.2.2*actualPortAuxCorrectedProductNative432 w))
    rw [←mul_assoc,←mul_assoc,hstep,hi]

end
end Paper
#print axioms Paper.actualPortAuxAwayMulNative432
#print axioms Paper.actualPortAuxSpanReplaceNative432

#print axioms Paper.actualPortAuxWholeSeparatedNative432
