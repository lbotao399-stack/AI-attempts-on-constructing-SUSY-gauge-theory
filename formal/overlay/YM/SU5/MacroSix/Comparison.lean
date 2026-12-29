--@upstream 1 9
color test averages over the four half-turns `tetra` on the chosen BIRTH pocket. Pays for link-size
--@upstream 12 29
variable {K : Calibration}{S T U V : Finset Cover}{b : SU.Species} (g : Fin 4 → GVertex)
variable {f : Family K} {i : SpinIdx} {j : SU.Slot} {x : Cover}

/-- The four images of `f` under the gauge functions `g`, and the fact that they cancel. -/
def Cancels (S : Finset Cover) (L : Submodule ℂ (Family K)) (f : Family K) : Prop :=
  ∃ F : Fin 4 → Family K, (∀ q, F q∈ L ∧ Circular S (g q) f (F q)) ∧ ∑ q, F q=0

lemma Cancels.zero (S : Finset Cover) (L : Submodule ℂ (Family K)) : Cancels g S L 0 :=
  ⟨fun _ ↦ 0,fun _ ↦ ⟨L.zero_mem,fun _ _ _ _ ↦ (map_zero _).symm⟩,by simp⟩
variable {g} in
lemma Cancels.add {S : Finset Cover} {L : Submodule ℂ (Family K)} {f h : Family K}
    (p : Cancels g S L f) (r : Cancels g S L h) : Cancels g S L (f+h) := by
  obtain ⟨F,a,e⟩ := p; obtain ⟨H,c,d⟩ := r
  exact ⟨fun q ↦ F q+H q,fun q ↦ ⟨L.add_mem (a q).1 (c q).1,Circular.add (g q) S (a q).2 (c q).2⟩,
    by rw [sum_add_distrib,e,d,add_zero]⟩
variable {g} in
lemma Cancels.smul {S : Finset Cover} {L : Submodule ℂ (Family K)} {f : Family K}
    (c : ℂ) (p : Cancels g S L f) : Cancels g S L (c • f) := by
  obtain ⟨F,a,e⟩ := p
  exact ⟨fun q ↦ c • F q,fun q ↦ ⟨L.smul_mem c (a q).1,Circular.scale (g q) S (a q).2 c⟩,
    by rw [← Finset.smul_sum,e,smul_zero]⟩

lemma living_circle (h : f∈ living K b S) (p : ∀ q, ∀ i∈ S,g q i=tetra q) :
    Cancels g S (living K b S) f := by
  refine Submodule.span_induction (p:=fun f _ ↦ Cancels g S (living K b S) f) ?_
    (Cancels.zero g S _) (fun _ _ _ _ p q ↦ p.add q) (fun a _ _ h ↦ h.smul a) h
  rintro _ ⟨x,i,k,h,u,e,rfl⟩
  refine ⟨fun q ↦ ∑ c, star ((matter (tetra q)).val k c) • creation K x i c,fun q ↦ ⟨?_,?_⟩,?_⟩
  · exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _
      (living_letter K x i c h u (Subsingleton.elim _ _))
  · intro N t v W
    let B := fun c ↦ basisC (K.c N) x i c
    change create (B k)=twist (quantU _) ((∑ c, star ((matter (tetra q)).val k c) • creation K x i c) N _)
    rw [show ((∑ c, star ((matter (tetra q)).val k c) • creation K x i c) N (simultaneous t W))=
      create (∑ c, star ((matter (tetra q)).val k c) • B c) by
        rw [map_sum]; simp only [Finset.sum_apply,Pi.smul_apply,map_smul]; rfl]
    rw [twist_create]; congr 1
    rw [map_sum]; simp only [map_smul]
    have ht (c : SU.Slot) : acts (tradew _ t).val (B c)=∑ d, (matter (tetra q)).val d c • B d := by
      change acts _ (basisC _ x i c)=_
      rw [turn_basisC,v _ u,p q _ u]
    simp_rw [ht,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
    have hm (d : SU.Slot) : ∑ c, star ((matter (tetra q)).val k c)*(matter (tetra q)).val d c=if d=k then 1 else 0 := by
      have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (matter (tetra q)).property) d) k
      rw [Matrix.mul_apply,Matrix.one_apply] at this
      rw [← this]; exact sum_congr rfl fun c _ ↦ by rw [Matrix.star_apply,mul_comm]
    simp_rw [hm]; simp [B]
  rw [Finset.sum_comm]
  refine sum_eq_zero fun c _ ↦ ?_
  rw [← Finset.sum_smul,← star_sum,tetra_entry,star_zero,zero_smul]

lemma dying_circle {g : GVertex} (h : f∈ dying K b S) (p : ∀ i∈ S,g i=1) : Circular S g f f := by
--@upstream 48 56
lemma stamp_circle (h : f∈ stamp K b U V) (u : U⊆ S) (v : V ⊆ S) (p : ∀ q, ∀ i∈ U,g q i=tetra q)
    (r : ∀ q, ∀ i∈ V,g q i=1) : Cancels g S (stamp K b U V) f := by
  refine Submodule.span_induction (p:=fun f _ ↦ Cancels g S (stamp K b U V) f) ?_
    (Cancels.zero g S _) (fun _ _ _ _ p q ↦ p.add q) (fun a _ _ h ↦ h.smul a) h
  rintro _ ⟨x,h,y,t,rfl|rfl⟩ <;> obtain ⟨F,a,e⟩ := living_circle g h p
  · exact ⟨fun q ↦ F q*y,fun q ↦ ⟨stamp_lr (a q).1 t,Circular.mul (g q) S (largerGauge u (a q).2)
      (largerGauge v (dying_circle t (r q)))⟩,by rw [← Finset.sum_mul,e,zero_mul]⟩
  exact ⟨fun q ↦ y*F q,fun q ↦ ⟨stamp_rl (a q).1 t,Circular.mul (g q) S
    (largerGauge v (dying_circle t (r q))) (largerGauge u (a q).2)⟩,by rw [← Finset.mul_sum,e,mul_zero]⟩

variable {A : Dome K}
lemma trivial_acts {g : GVertex} (h : A∈ bay K S true) (e : ∀ i∈ S, g i=1) : pennant K g A=A := by
--@upstream 71 74
lemma colored_stamp (h : A.val ∈ stamp K b U V) (p : ∀ q, ∀ i∈ U,g q i=tetra q)
    (r : ∀ q, ∀ i∈ V,g q i=1) : ∑ q, pennant K (g q) A=0 := by
  let S := U∪V; let u : U⊆ S:= Finset.subset_union_left; let v : V⊆ S:= Finset.subset_union_right
  obtain ⟨F,a,e⟩ := stamp_circle g h u v p r
  let B : Fin 4 → Dome K := fun q ↦ ⟨F q,broadCompile _ _ (stamp_test (a q).1 u v)⟩
  have hB (q) : pennant K (g q) A=B q := appointed K S (g q) A _ (a q).2 (stamp_test (a q).1 u v)
  simp_rw [hB]
  exact Subtype.ext (by rw [AddSubmonoidClass.coe_finset_sum]; exact e)
--@upstream 81 86
variable {K : Calibration} {M : Prices K} {S T U V : Finset Cover} {b : SU.Species}
variable {f g : Dome K} (p : Fin 4 → GVertex)

-- any eligible pure product pieces of the summand, tested at those gauges
-- using C-linear Pennant only. Whole product summand may be assumed singlet;
-- then get the gauge Ward option with no Ward hypothesis on matter marginal.
def census (K : Calibration) (p : Fin 4 → GVertex) : Submodule ℂ (Dome K) :=
  Submodule.span ℂ { f | ∃ x∈ Gate K, ∃ y∈ Mantle K, ∑ q, pennant K (p q) y=0 ∧ f=x*y}
lemma census_here {x y : Dome K}(h : x∈ Gate K) (g : y∈ Mantle K) (e : ∑ q, pennant K (p q) y=0) :
    x*y∈ census K p := Submodule.subset_span (show _ ∈ _ from ⟨x,h,y,g,e,rfl⟩)
lemma enroll (h : f.val ∈ ribbon K S b U V) (u : U⊆ S) (v : V⊆ S)
    (t : ∀ q, ∀ i∈ U,p q i=tetra q) (e : ∀ q, ∀ i∈ V,p q i=1) : f ∈ census K p := by
  let Q := census K p
--@upstream 102 110
lemma enroll_more (h : f∈ census K p) (u : g∈ bay K S true) (t : ∀ q, ∀ i∈ S,p q i=1) :
    f*g ∈ census K p := by
  let D:= census K p
--@upstream 114 121
  simp_rw [map_mul,trivial_acts (word_locates S K i true) (t _)]; rw [← Finset.sum_mul,e,zero_mul]

lemma split_void (h : f ∈ census K p) (u : Split M) (e : ∀ q, pennant K (p q) f=f)
    (t : (∀ q, GatesPrice M (p q)) ∨ ∀ q, MantlesPrice M (p q)) : M f=0 := by
  rcases t with t|t
  · have he : ∑ q, M (pennant K (p q) f)=0 := by
      refine Submodule.span_induction (p:=fun f _ ↦ ∑ q, M (pennant K (p q) f)=0) ?_ (by simp)
        (fun a b _ _ p q ↦ by simp only [map_add,sum_add_distrib,p,q,add_zero])
        (fun c a _ h ↦ by simp only [map_smul,← Finset.smul_sum,h,smul_zero]) h
      rintro f ⟨a,h,c,g,e,rfl⟩
      have hq (q) : M (pennant K (p q) (a*c))=M a*M (pennant K (p q) c) := by
        rw [map_mul,u.pixel _ (gateWard (p q) h) _ (mantleWard (p q) g),t q _ h]
      simp_rw [hq]; rw [← Finset.mul_sum,← map_sum,e,map_zero,mul_zero]
    simp_rw [e] at he; simpa using he
--@upstream 136 140
  have he : ∑ q, M (pennant K (p q) c)=0 := by rw [← map_sum,e,map_zero]
  simp_rw [fun q ↦ t q c g] at he; simpa using he
--@upstream 146 151
    (c : f∈ enclave K) (t' : g∈ bay K T true) (e : ∀ q, ∀ i∈ U,p q i=tetra q)
    (d : ∀ q, ∀ i∈ V,p q i=1) (t : ∀ q, ∀ i∈ T,p q i=1) (s : Split M)
    (k : (∀ q, GatesPrice M (p q)) ∨ ∀ q, MantlesPrice M (p q)) : M (f*g)=0 :=
  split_void p (enroll_more p (enroll p h u v e d) t' t) s
    (fun q ↦ by rw [map_mul,(colorFixed K).1 c (p q),trivial_acts t' (t q)]) k

def litPocket (U : Finset Cover) (q : Fin 4) : GVertex := fun i : Cover ↦ if i∈U then tetra q else 1
--@upstream 159 162
  (fun _ i h ↦ if_pos h) (fun _ i h ↦ if_neg (Finset.disjoint_left.mp d h))
  (fun _ i h ↦ if_neg (Finset.disjoint_left.mp t h)) k.1 (k.2.imp (fun v _ ↦ v _) (fun h _ ↦ h _))
--@upstream 165 171
