import FreeReflectionSmearing

/-! The free reference uniform shifted-word bound requires no Fock
reconstruction. Every actual pair is uniformly separated in time,
including cross pairs between the fixed negative reflected word
and the positive word translated further by t≥0. -/
noncomputable section
open MeasureTheory Set LatticeGap LatticeDag.FieldNodes
open scoped BigOperators ComplexConjugate
namespace LinearJets.RadialGaussian

theorem ordered_integral_uniform {k:ℕ} (f:Fin k→Test) (hf:TimeOrdered f)
    (V:Fin k→Label) (y:ℝ→(Fin k→E4)→(Fin k→E4))
    (hmargin:∀ δ>0, (∀ x:Fin k→E4,(∀ j,x j∈tsupport(f j)) →
        ∀ i j,i≠j→δ≤|x i 0-x j 0|) →
      ∀ t≥0,∀ x:Fin k→E4,(∀ j,x j∈tsupport(f j)) →
        ∀ i j,i≠j→δ≤|y t x i 0-y t x j 0|) :
    ∃ C:ℝ,∀ t≥0,‖∫ x:Fin k→E4,GLabels k (y t x) V*∏ j,f j (x j)‖≤C := by
  classical
  obtain ⟨δ,hδ,margin⟩:=uniform_time_margin f hf
  obtain ⟨B,hB,bd⟩:=bounded_labels δ hδ V
  let P:=fun x:Fin k→E4=>∏ j,f j (x j)
  refine ⟨∫ x:Fin k→E4,B*‖P x‖,fun t ht=>?_⟩
  apply norm_integral_le_of_norm_le
  · exact ((profile_product_integrable f).norm).const_mul B
  · apply Filter.Eventually.of_forall
    intro x
    by_cases hx:∀ j,x j∈tsupport(f j)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (bd _ (hmargin δ hδ margin t ht x hx)) (norm_nonneg _)
    · have h0:P x=0:=by
        push_neg at hx
        obtain ⟨j,hj⟩:=hx
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        exact image_eq_zero_of_notMem_tsupport hj
      simp [P,h0]

def shiftPositiveBlock {k:ℕ} (m:ℕ) (t:ℝ) (x:Fin k→E4):Fin k→E4 :=
  fun i=>if i.val<m then x i else x i+t•e0

theorem block_time_margin {k:ℕ} (m:ℕ) (f:Fin k→Test) (hf:TimeOrdered f)
    (δ:ℝ) (hδ:0<δ)
    (margin:∀ x:Fin k→E4,(∀ j,x j∈tsupport(f j)) →
      ∀ i j,i≠j→δ≤|x i 0-x j 0|)
    (t:ℝ) (ht:0≤t) (x:Fin k→E4) (hx:∀ j,x j∈tsupport(f j)) :
    ∀ i j,i≠j→δ≤|shiftPositiveBlock m t x i 0-shiftPositiveBlock m t x j 0| := by
  intro i j hij
  have e:=margin x hx i j hij
  by_cases hi:i.val<m <;> by_cases hj:j.val<m
  · simpa [shiftPositiveBlock,hi,hj] using e
  · have hlt:i<j:=by omega
    have a:=hf.2 i j hlt _ (hx i) _ (hx j)
    rw [abs_of_neg (sub_neg.mpr a)] at e
    simp only [shiftPositiveBlock,hi,hj,if_true,if_false,e0,EuclideanSpace.single,PiLp.add_apply,PiLp.smul_apply]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hlt:j<i:=by omega
    have a:=hf.2 j i hlt _ (hx j) _ (hx i)
    rw [abs_of_pos (sub_pos.mpr a)] at e
    simp only [shiftPositiveBlock,hi,hj,if_true,if_false,e0,EuclideanSpace.single,PiLp.add_apply,PiLp.smul_apply]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · simpa [shiftPositiveBlock,hi,hj,e0,EuclideanSpace.single] using e

theorem shifted_block_bounded {k:ℕ} (m:ℕ) (f:Fin k→Test) (hf:TimeOrdered f)
    (V:Fin k→Label) :
    ∃ C:ℝ,∀ t≥0,‖∫ x:Fin k→E4,GLabels k (shiftPositiveBlock m t x) V*∏ j,f j (x j)‖≤C :=
  ordered_integral_uniform f hf V (shiftPositiveBlock m) (block_time_margin m f hf)

#print axioms LinearJets.RadialGaussian.shifted_block_bounded
end LinearJets.RadialGaussian

namespace LinearJets.RadialGaussian
theorem moved_word_unique (y:E4) (F Ft:Wd) (h:Moved y F Ft) :
    Ft=movedSpaceWord y F := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [movedSpaceWord,List.map_cons]
    congr
    apply Prod.ext h.1
    ext x
    have a:=h.2 (x-y)
    simpa using a

theorem moved_positive_time (t:ℝ) (ht:0≤t) (F:Wd) (hF:Positive F) :
    Positive (movedSpaceWord (t•e0) F) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
    exact (hF.1.1 _ hq).comp_homeomorph (Homeomorph.subRight _)
  · unfold movedSpaceWord
    rw [List.pairwise_map]
    refine hF.1.2.imp fun {p q} h x hx z hz=>?_
    have e:=h _ (movedSpaceWord_support _ p.2 _ hx) _ (movedSpaceWord_support _ q.2 _ hz)
    simp only [PiLp.sub_apply,PiLp.smul_apply,e0,EuclideanSpace.single] at e
    linarith
  · intro p hp x hx
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
    have e:=hF.2 _ hq _ (movedSpaceWord_support _ q.2 _ hx)
    simp only [PiLp.sub_apply,PiLp.smul_apply,e0,EuclideanSpace.single] at e
    linarith

/-- Arbitrary Moved witness is the actual translated Schwartz word,
not a chosen unrelated state or profile. The only list geometric input
is ordered concatenation of the negative reflected half with the
positive translated half. -/
theorem bounded_word_of_ordered (F F':Wd) (h0:Ordered (F'++F))
    (ht:∀ t≥0, Ordered (F'++movedSpaceWord (t•e0) F)) :
    ∃ C:ℝ,∀ t≥0,‖val SLabels (F'++movedSpaceWord (t•e0) F)‖≤C := by
  let m:=F'.length
  let n:=F.length
  let VL:Fin m→Label:=fun i=>(F'.get i).1
  let VR:Fin n→Label:=fun i=>(F.get i).1
  let fL:Fin m→Test:=fun i=>(F'.get i).2
  let fR:Fin n→Test:=fun i=>(F.get i).2
  let V:Fin(m+n)→Label:=Fin.addCases VL VR
  let f:Fin(m+n)→Test:=Fin.addCases fL fR
  let g(t:ℝ):Fin(m+n)→Test:=Fin.addCases fL
    (fun j=>SchwartzMap.compSubConstCLM ℂ (t•e0) (fR j))
  have eq0:List.ofFn(fun j:Fin(m+n)=>(V j,f j))=F'++F:=by
    rw [List.ofFn_add]
    simp [V,f,VL,VR,fL,fR,List.ofFn_get]
  have eqt(t:ℝ):List.ofFn(fun j:Fin(m+n)=>(V j,g t j))=
      F'++movedSpaceWord (t•e0) F:=by
    rw [List.ofFn_add]
    simp [movedSpaceWord,V,g,VL,VR,fL,fR,List.ofFn_get,List.map_ofFn]
  have hf:TimeOrdered f:=by
    rw [←eq0] at h0
    simpa using Recon.WordSpaceForm.timeOrdered h0
  have hg(t:ℝ)(ht0:0≤t):TimeOrdered (g t):=by
    have e:=ht t ht0
    rw [←eqt] at e
    simpa using Recon.WordSpaceForm.timeOrdered e
  obtain ⟨C,hC⟩:=shifted_block_bounded m f hf V
  refine ⟨C,fun t ht0=>?_⟩
  have ev:val SLabels (List.ofFn(fun j:Fin(m+n)=>(V j,g t j)))=
      SLabels (m+n) V (g t):=by simp [val]
  rw [←eqt,ev,labels_kernel _ _ _ (hg t ht0)]
  let y:Fin(m+n)→E4:=Fin.addCases (fun _=>0) (fun _=>t•e0)
  have eqMove(x:Fin(m+n)→E4):x+y=shiftPositiveBlock m t x:=by
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro i; simp [y,shiftPositiveBlock,i.isLt]
    · intro j; simp [y,shiftPositiveBlock,Fin.val_natAdd,not_lt_of_ge(Nat.le_add_right _ _)]
  have eqProfile(x:Fin(m+n)→E4)(j:Fin(m+n)):g t j ((x+y) j)=f j (x j):=by
    refine Fin.addCases ?_ ?_ j
    · intro i; simp [g,f,y]
    · intro j; simp [g,f,y,add_sub_cancel_right]
  have q:=integral_add_right_eq_self
    (fun x:Fin(m+n)→E4=>GLabels (m+n) x V*∏ j,g t j (x j)) y
  rw [←q]
  simpa only [eqMove,eqProfile] using hC t ht0

#print axioms LinearJets.RadialGaussian.bounded_word_of_ordered
end LinearJets.RadialGaussian

namespace LinearJets.RadialGaussian
theorem reflected_negative (o:Ops) (F F':Wd) (hF:Positive F)
    (hr:Reflected o F F') :
    Ordered F' ∧ ∀ p∈F',∀ x∈tsupport p.2,x 0<0 := by
  have hn:F.length=F'.length:=by simpa using hr.length_eq
  let rev:Fin F'.length→Fin F.length:=fun i=>Fin.cast hn.symm (Fin.revPerm i)
  have reads:∀ i:Fin F'.length, ∀ x,
      (F'.get i).2 (flip x)=conj ((F.get (rev i)).2 x):=by
    intro i x
    have h:=hr.get (i:= (rev i).val) (rev i).isLt (by simpa [hn] using (rev i).isLt)
    simpa [rev,Fin.revPerm,List.get_reverse'] using h.2 x
  have support_read:∀ i:Fin F'.length,
      tsupport (F'.get i).2=flipNativeIso.toHomeomorph ⁻¹' tsupport (F.get (rev i)).2:=
    fun i=>reflected_support (reads i)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨i,rfl⟩:=List.mem_iff_get.mp hp
    change IsCompact (tsupport (F'.get i).2)
    rw [support_read]
    exact flipNativeIso.toHomeomorph.isCompact_preimage (hF.1.1 _ (List.get_mem ..)).isCompact
  · rw [List.pairwise_iff_get]
    intro i j hij x hx y hy
    have hji:rev j<rev i:=by simp [rev,Fin.revPerm]; omega
    have a:flip x∈tsupport(F.get(rev i)).2:=by simpa [support_read] using hx
    have b:flip y∈tsupport(F.get(rev j)).2:=by simpa [support_read] using hy
    have e:=List.pairwise_iff_get.mp hF.1.2 _ _ hji _ b _ a
    simpa [flip_component] using e
  · intro p hp x hx
    obtain ⟨i,rfl⟩:=List.mem_iff_get.mp hp
    have a:flip x∈tsupport (F.get (rev i)).2:=by simpa [support_read] using hx
    have e:=hF.2 _ (List.get_mem ..) _ a
    simpa [flip_component] using e

theorem reflected_append_ordered (o:Ops) (F F':Wd) (hF:Positive F)
    (hr:Reflected o F F') (K:Wd) (hK:Positive K) : Ordered(F'++K) := by
  obtain ⟨h',neg⟩:=reflected_negative o F F' hF hr
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with a|a
    · exact h'.1 _ a
    · exact hK.1.1 _ a
  · refine List.pairwise_append.mpr ⟨h'.2,hK.1.2,?_⟩
    intro p hp q hq x hx y hy
    exact lt_trans (neg _ hp _ hx) (hK.2 _ hq _ hy)

theorem actual_reflection_bounded (o:Ops) :
    ∀ F F' (Ft:ℝ→Wd),Positive F→Reflected o F F'→
      (∀ t≥0,Moved (t•e0) F (Ft t))→
      ∃ C:ℝ,∀ t≥0,‖val SLabels (F'++Ft t)‖≤C := by
  intro F F' Ft hF hr hm
  obtain ⟨C,hC⟩:=bounded_word_of_ordered F F'
    (reflected_append_ordered o F F' hF hr F hF)
    (fun t ht=>reflected_append_ordered o F F' hF hr _
      (moved_positive_time t ht F hF))
  exact ⟨C,fun t ht=>by rw [moved_word_unique _ _ _ (hm t ht)];exact hC t ht⟩

#print axioms LinearJets.RadialGaussian.actual_reflection_bounded
end LinearJets.RadialGaussian
