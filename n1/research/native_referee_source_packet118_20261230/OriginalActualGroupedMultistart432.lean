import Paper.Pfaffian
open Matrix Equiv
open scoped BigOperators
noncomputable section
namespace U08Rect
variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
lemma rect_pairs (A : Matrix n n ℂ) (B : Matrix n (ι × Bool) ℂ) (s : Perm (ι × Bool)) :
    ∏ i, (Bᵀ*A*B) (s (i,false)) (s (i,true)) =
      ∑ f : ι × Bool → n, (∏ p, B (f p) (s p))*∏ i, A (f (i,false)) (f (i,true)) := by
  have h : ∀ i, (Bᵀ*A*B) (s (i,false)) (s (i,true)) =
      ∑ g : Bool → n, (∏ b, B (g b) (s (i,b)))*A (g false) (g true) := by
    intro i
    rw [← (Equiv.boolArrowEquivProd n).symm.sum_comp,Fintype.sum_prod_type,Matrix.mul_apply,Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Matrix.transpose_apply]; ring
  simp_rw [h]
  rw [Finset.prod_univ_sum,Fintype.piFinset_univ,← (Equiv.curry ι Bool n).sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib,Fintype.prod_prod_type]; rfl
omit [DecidableEq n] in
theorem rect_pf (A : Matrix n n ℂ) (B : Matrix n (ι × Bool) ℂ) :
    Paper.pfaffian (Equiv.refl (ι × Bool)) (Bᵀ*A*B) =
      ∑ f : ι × Bool → n, det (of fun p q => B (f p) q) * ∏ i, A (f (i,false)) (f (i,true)) := by
  have key : ∀ f : ι × Bool → n, ∑ s : Perm (ι × Bool), ((Perm.sign s : ℤ):ℂ)*∏ p, B (f p) (s p)=
      det (of fun p q => B (f p) q) := by
    intro f; rw [← Matrix.det_transpose,Matrix.det_apply']; rfl
  unfold Paper.pfaffian
  simp only [Equiv.refl_apply]
  simp_rw [rect_pairs,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← key,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def weightedPair (w : κ → ℂ) : Matrix (κ × Bool) (κ × Bool) ℂ :=
  fun p q => if p.1 = q.1 then (if p.2 = q.2 then 0 else if q.2 then w p.1 else -w p.1) else 0

noncomputable def validChoices : Finset (ι × Bool → κ × Bool) := by
  classical
  exact Finset.univ.filter fun f => Function.Injective f ∧ ∀ i, (f (i,false)).1 = (f (i,true)).1

theorem rect_weighted_pair (w : κ → ℂ) (B : Matrix (κ × Bool) (ι × Bool) ℂ) :
    Paper.pfaffian (Equiv.refl (ι × Bool)) (Bᵀ*weightedPair w*B) =
      (validChoices (ι := ι) (κ := κ)).sum (fun f =>
        det (of fun p q => B (f p) q) * ∏ i, weightedPair w (f (i,false)) (f (i,true))) := by
  classical
  rw [rect_pf]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro f _ hf
  have hbad : ¬(Function.Injective f ∧ ∀ i, (f (i,false)).1 = (f (i,true)).1) := by
    simpa [validChoices] using hf
  by_cases h : Function.Injective f
  · have h' : ¬ ∀ i, (f (i,false)).1 = (f (i,true)).1 := fun h' => hbad ⟨h,h'⟩
    push Not at h'
    obtain ⟨i,hi⟩ := h'
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [weightedPair,hi]),mul_zero]
  · unfold Function.Injective at h
    push Not at h
    obtain ⟨p,q,hpq,hn⟩ := h
    rw [Matrix.det_zero_of_row_eq hn (by funext r; simp [hpq]),zero_mul]
def weightDiag (w : κ → ℂ) : Matrix (κ × Bool) (κ × Bool) ℂ :=
  diagonal fun p => if p.2 then 1 else w p.1

theorem weighted_pair_congr (w : κ → ℂ) :
    weightedPair w = (weightDiag w)ᵀ * Paper.pairing (Equiv.refl (κ × Bool)) * weightDiag w := by
  ext ⟨i,b⟩ ⟨j,c⟩
  rw [weightDiag, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (if i = j then (if b = c then 0 else if c then w i else -w i) else 0) = _
  by_cases h : i = j
  · subst j
    cases b <;> cases c <;> simp [Paper.pairing]
  · simp [Paper.pairing,h]

theorem weighted_square (w : κ → ℂ) (B : Matrix (κ × Bool) (κ × Bool) ℂ) :
    Paper.pfaffian (Equiv.refl (κ × Bool)) (Bᵀ * weightedPair w * B) =
      det B * (∏ i, w i) * Paper.pfaffian (Equiv.refl (κ × Bool)) (Paper.pairing (Equiv.refl (κ × Bool))) := by
  rw [Paper.pfaffian_congr,weighted_pair_congr,Paper.pfaffian_congr]
  have d : det (weightDiag w) = ∏ i, w i := by
    rw [weightDiag,Matrix.det_diagonal,Fintype.prod_prod_type]
    simp
  rw [d]
  ring
def liftMap (e : ι ↪ κ) (g : ι × Bool → ι × Bool) :
    ι × Bool → κ × Bool := fun p => (e (g p).1,(g p).2)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem liftMap_inj (e : ι ↪ κ) : Function.Injective (liftMap e) := by
  intro f g h
  funext p
  have hp := congrFun h p
  exact Prod.ext (e.injective (congrArg Prod.fst hp)) (congrArg (fun x : κ × Bool => x.2) hp)

noncomputable def modeFiber (e : ι ↪ κ) : Finset (ι × Bool → κ × Bool) := by
  classical
  exact validChoices.filter fun f => ∀ p, ∃ q : ι × Bool, (e q.1,q.2) = f p

theorem modeFiber_image (e : ι ↪ κ) :
    modeFiber e = (validChoices (ι := ι) (κ := ι)).image (liftMap e) := by
  classical
  ext f
  simp only [modeFiber,validChoices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨⟨hinj,hpair⟩,hr⟩
    choose g hg using hr
    refine ⟨g, ⟨?_,?_⟩,funext hg⟩
    · intro p q hpq
      apply hinj
      rw [← hg p,← hg q,hpq]
    · intro i
      apply e.injective
      have hh := hpair i
      rw [← hg (i,false),← hg (i,true)] at hh
      exact hh
  · rintro ⟨g,⟨hinj,hpair⟩,rfl⟩
    refine ⟨⟨?_,?_⟩,fun p => ⟨g p,rfl⟩⟩
    · intro p q hpq
      apply hinj
      exact Prod.ext (e.injective (congrArg Prod.fst hpq)) (congrArg (fun x : κ × Bool => x.2) hpq)
    · intro i
      exact congrArg e (hpair i)

def restrictedMatrix (e : ι ↪ κ) (B : Matrix (κ × Bool) (ι × Bool) ℂ) :
    Matrix (ι × Bool) (ι × Bool) ℂ := fun p q => B (e p.1,p.2) q

omit [Fintype ι] [Fintype κ] in
theorem weightedPair_lift (e : ι ↪ κ) (w : κ → ℂ)
    (g : ι × Bool → ι × Bool) (p q : ι × Bool) :
    weightedPair w (liftMap e g p) (liftMap e g q) =
      weightedPair (w ∘ e) (g p) (g q) := by
  simp [weightedPair,liftMap,e.injective.eq_iff]

theorem modeFiber_coeff (e : ι ↪ κ) (w : κ → ℂ)
    (B : Matrix (κ × Bool) (ι × Bool) ℂ) :
    (modeFiber e).sum (fun f => det (of fun p q => B (f p) q) *
      ∏ i, weightedPair w (f (i,false)) (f (i,true))) =
      det (restrictedMatrix e B) * (∏ i, w (e i)) *
        Paper.pfaffian (Equiv.refl (ι × Bool)) (Paper.pairing (Equiv.refl (ι × Bool))) := by
  classical
  rw [modeFiber_image,Finset.sum_image (fun _ _ _ _ h => liftMap_inj e h)]
  calc
    _ = (validChoices (ι := ι) (κ := ι)).sum (fun g =>
          det (of fun p q => restrictedMatrix e B (g p) q) *
          ∏ i, weightedPair (w ∘ e) (g (i,false)) (g (i,true))) := by
      apply Finset.sum_congr rfl
      intro g _
      simp only [weightedPair_lift]
      rfl
    _ = Paper.pfaffian (Equiv.refl (ι × Bool)) ((restrictedMatrix e B)ᵀ *
          weightedPair (w ∘ e) * restrictedMatrix e B) := (rect_weighted_pair _ _).symm
    _ = _ := weighted_square _ _
theorem normalized_modeFiber_coeff (e : ι ↪ κ) (w : κ → ℂ)
    (B : Matrix (κ × Bool) (ι × Bool) ℂ) :
    (modeFiber e).sum (fun f => det (of fun p q => B (f p) q) *
      ∏ i, weightedPair w (f (i,false)) (f (i,true))) /
      Paper.pfaffian (Equiv.refl (ι × Bool)) (Paper.pairing (Equiv.refl (ι × Bool))) =
      det (restrictedMatrix e B) * (∏ i, w (e i)) := by
  rw [modeFiber_coeff,mul_div_cancel_right₀ _ (Paper.pfaffian_pairing _)]

theorem modeFiber_range (e : ι ↪ κ) {f : ι × Bool → κ × Bool} (hf : f ∈ modeFiber e) :
    Set.range f = Set.range (fun p : ι × Bool => (e p.1,p.2)) := by
  classical
  rw [modeFiber_image] at hf
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
  have hinj : Function.Injective g := (show Function.Injective g ∧ ∀ i, (g (i,false)).1=(g (i,true)).1 by
    simpa [validChoices] using hg).1
  have hs : Function.Surjective g := Finite.injective_iff_surjective.mp hinj
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨g p,rfl⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨p,rfl⟩ := hs q
    exact ⟨p,rfl⟩

theorem valid_mode_inj (f : ι × Bool → κ × Bool)
    (hf : f ∈ validChoices (ι := ι) (κ := κ)) :
    Function.Injective fun i => (f (i,false)).1 := by
  classical
  have h : Function.Injective f ∧ ∀ i, (f (i,false)).1=(f (i,true)).1 := by
    simpa [validChoices] using hf
  intro i j hij
  have ne : (f (i,false)).2 ≠ (f (i,true)).2 := fun q => by
    have hh := h.1 (Prod.ext (h.2 i) q)
    exact Bool.false_ne_true (congrArg (fun p : ι × Bool => p.2) hh)
  have q : (f (j,false)).2=(f (i,false)).2 ∨ (f (j,false)).2=(f (i,true)).2 := by
    revert ne
    generalize (f (i,false)).2=a
    generalize (f (i,true)).2=b
    generalize (f (j,false)).2=c
    revert a b c
    decide
  rcases q with q | q
  · have hh := h.1 (a₁:=(j,false)) (a₂:=(i,false)) (Prod.ext hij.symm q)
    exact (congrArg Prod.fst hh).symm
  · have hh := h.1 (a₁:=(j,false)) (a₂:=(i,true)) (Prod.ext (hij.symm.trans (h.2 i)) q)
    exact (congrArg Prod.fst hh).symm

theorem valid_has_modeFiber (f : ι × Bool → κ × Bool) (hf : f ∈ validChoices (ι := ι) (κ := κ)) :
    ∃ e : ι ↪ κ, f ∈ modeFiber e := by
  classical
  let e : ι ↪ κ := ⟨fun i => (f (i,false)).1,valid_mode_inj f hf⟩
  refine ⟨e,Finset.mem_filter.mpr ⟨hf,?_⟩⟩
  intro p
  refine ⟨(p.1,(f p).2),?_⟩
  rcases p with ⟨i,b⟩
  cases b
  · rfl
  · have h : Function.Injective f ∧ ∀ i, (f (i,false)).1=(f (i,true)).1 := by
      simpa [validChoices] using hf
    exact Prod.ext (h.2 i) rfl

def modeKey (f : ι × Bool → κ × Bool) : Finset (κ × Bool) :=
  Finset.univ.image f

def embeddingKey (e : ι ↪ κ) : Finset (κ × Bool) :=
  modeKey (fun p : ι × Bool => (e p.1,p.2))

noncomputable def actualKeys : Finset (Finset (κ × Bool)) :=
  (validChoices (ι := ι) (κ := κ)).image modeKey

theorem modeFiber_key (e : ι ↪ κ) :
    modeFiber e = (validChoices (ι := ι) (κ := κ)).filter
      (fun f => modeKey f = embeddingKey e) := by
  classical
  ext f
  constructor
  · intro h
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,?_⟩
    have hrange := modeFiber_range e h
    ext x
    simpa [modeKey,embeddingKey,Set.mem_range] using Set.ext_iff.mp hrange x
  · intro h
    obtain ⟨hv,hkey⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨hv,?_⟩
    intro p
    have hp : f p ∈ modeKey f := Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
    rw [hkey] at hp
    simpa [embeddingKey,modeKey] using hp

def fiberTerm (w : κ → ℂ) (B : Matrix (κ × Bool) (ι × Bool) ℂ)
    (f : ι × Bool → κ × Bool) : ℂ :=
  det (of fun p q => B (f p) q) * ∏ i, weightedPair w (f (i,false)) (f (i,true))

noncomputable def modeCoeff (w : κ → ℂ) (B : Matrix (κ × Bool) (ι × Bool) ℂ)
    (A : Finset (κ × Bool)) : ℂ :=
  ((validChoices (ι := ι) (κ := κ)).filter (fun f => modeKey f = A)).sum (fiberTerm w B) /
    Paper.pfaffian (Equiv.refl (ι × Bool)) (Paper.pairing (Equiv.refl (ι × Bool)))

theorem actual_modeCoeff (w : κ → ℂ) (B : Matrix (κ × Bool) (ι × Bool) ℂ)
    {A : Finset (κ × Bool)} (hA : A ∈ actualKeys (ι := ι) (κ := κ)) :
    ∃ e : ι ↪ κ, A = embeddingKey e ∧
      modeCoeff w B A = det (restrictedMatrix e B) * ∏ i, w (e i) := by
  classical
  obtain ⟨f,hf,hkey⟩ := Finset.mem_image.mp hA
  obtain ⟨e,he⟩ := valid_has_modeFiber f hf
  have heq := (Finset.mem_filter.mp (modeFiber_key e ▸ he)).2
  refine ⟨e,hkey.symm.trans heq,?_⟩
  rw [← hkey,heq,modeCoeff,← modeFiber_key]
  exact normalized_modeFiber_coeff e w B

theorem actual_modeSum (w : κ → ℂ) (B : Matrix (κ × Bool) (ι × Bool) ℂ) :
    Paper.pfaffian (Equiv.refl (ι × Bool)) (Bᵀ * weightedPair w * B) /
      Paper.pfaffian (Equiv.refl (ι × Bool)) (Paper.pairing (Equiv.refl (ι × Bool))) =
      (actualKeys (ι := ι) (κ := κ)).sum (modeCoeff w B) := by
  classical
  rw [rect_weighted_pair]
  change (validChoices (ι := ι) (κ := κ)).sum (fiberTerm w B) / _ = _
  have hmaps : ∀ f ∈ (validChoices (ι := ι) (κ := κ)), modeKey f ∈ actualKeys (ι := ι) (κ := κ) :=
    fun f hf => Finset.mem_image.mpr ⟨f,hf,rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fiberTerm w B),Finset.sum_div]
  rfl

variable {σ : Type*} [DecidableEq σ]

def pairedHeightKey (h : κ → σ) (A : Finset (κ × Bool)) : Multiset σ :=
  A.val.map (fun p => h p.1)

theorem actual_grouped_height_l1 (h : κ → σ) (w : κ → ℂ)
    (B : Matrix (κ × Bool) (ι × Bool) ℂ) :
    ((actualKeys (ι := ι) (κ := κ)).image (pairedHeightKey h)).sum
      (fun α => ‖((actualKeys (ι := ι) (κ := κ)).filter
        (fun A => pairedHeightKey h A = α)).sum (modeCoeff w B)‖) ≤
      (actualKeys (ι := ι) (κ := κ)).sum (fun A => ‖modeCoeff w B A‖) := by
  classical
  calc
    _ ≤ ((actualKeys (ι := ι) (κ := κ)).image (pairedHeightKey h)).sum
          (fun α => ((actualKeys (ι := ι) (κ := κ)).filter
            (fun A => pairedHeightKey h A = α)).sum (fun A => ‖modeCoeff w B A‖)) := by
      exact Finset.sum_le_sum (fun α _ => norm_sum_le _ _)
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun A hA => Finset.mem_image.mpr ⟨A,hA,rfl⟩) _

end U08Rect

noncomputable section
namespace U08Rect
open Matrix Equiv
open scoped BigOperators
variable {ι κ σ ξ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [DecidableEq σ] [Fintype ξ]

/-- Actual literal row index labels each occurrence separately. In the
    transposed matrix B the physical source occurrences are columns. -/
def multistartRows (B:(ι×Bool)→ξ→(κ×Bool)→ℂ):
    Matrix (κ×Bool) (ι×Bool) ℂ:=fun p q=>∑ t:ξ,B q t p

def pickedRows (B:(ι×Bool)→ξ→(κ×Bool)→ℂ)(t:(ι×Bool)→ξ):
    Matrix (κ×Bool) (ι×Bool) ℂ:=fun p q=>B q (t q) p

omit [Fintype κ] [DecidableEq κ] in
theorem actualDetMultistart (B:(ι×Bool)→ξ→(κ×Bool)→ℂ)
    (f:(ι×Bool)→κ×Bool):
    det (of fun p q=>multistartRows B (f p) q)=
      ∑ t:(ι×Bool)→ξ,det (of fun p q=>pickedRows B t (f p) q):=by
  classical
  simp only [Matrix.det_apply',of_apply,multistartRows,pickedRows]
  simp_rw [Finset.prod_univ_sum (fun _=>Finset.univ),Fintype.piFinset_univ,Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype κ] in
theorem actualFiberMultistart (w:κ→ℂ)(B:(ι×Bool)→ξ→(κ×Bool)→ℂ)
    (f:(ι×Bool)→κ×Bool):
    fiberTerm w (multistartRows B) f= ∑ t:(ι×Bool)→ξ,fiberTerm w (pickedRows B t) f:=by
  classical
  simp only [fiberTerm,actualDetMultistart,Finset.sum_mul]

theorem actualModeMultistart (w:κ→ℂ)(B:(ι×Bool)→ξ→(κ×Bool)→ℂ)
    (A:Finset (κ×Bool)):
    modeCoeff w (multistartRows B) A= ∑ t:(ι×Bool)→ξ,modeCoeff w (pickedRows B t) A:=by
  classical
  unfold modeCoeff
  simp_rw [actualFiberMultistart]
  rw [Finset.sum_comm,Finset.sum_div]

def heightCoeff (h:κ→σ)(w:κ→ℂ)(B:Matrix (κ×Bool) (ι×Bool) ℂ)(α:Multiset σ):ℂ:=
  ((actualKeys (ι:=ι) (κ:=κ)).filter (fun A=>pairedHeightKey h A=α)).sum (modeCoeff w B)

theorem actualHeightMultistart (h:κ→σ)(w:κ→ℂ)(B:(ι×Bool)→ξ→(κ×Bool)→ℂ)(α:Multiset σ):
    heightCoeff h w (multistartRows B) α=∑ t:(ι×Bool)→ξ,heightCoeff h w (pickedRows B t) α:=by
  classical
  unfold heightCoeff
  simp_rw [actualModeMultistart]
  exact Finset.sum_comm

def heightL1 (h:κ→σ)(w:κ→ℂ)(B:Matrix (κ×Bool) (ι×Bool) ℂ):ℝ:=
  ((actualKeys (ι:=ι) (κ:=κ)).image (pairedHeightKey h)).sum (fun α=>‖heightCoeff h w B α‖)

theorem actualGroupedMultistartL1 (h:κ→σ)(w:κ→ℂ)(B:(ι×Bool)→ξ→(κ×Bool)→ℂ):
    heightL1 h w (multistartRows B)≤∑ t:(ι×Bool)→ξ,heightL1 h w (pickedRows B t):=by
  classical
  unfold heightL1
  simp_rw [actualHeightMultistart]
  calc
    _≤((actualKeys (ι:=ι) (κ:=κ)).image (pairedHeightKey h)).sum
      (fun α=>∑ t:(ι×Bool)→ξ,‖heightCoeff h w (pickedRows B t) α‖) :=
       Finset.sum_le_sum (fun α _=>norm_sum_le _ _)
    _=_:=Finset.sum_comm

def signedDifference (B:(ι×Bool)→ℕ→(κ×Bool)→ℂ)(q:ι×Bool)(t:ℕ)(p:κ×Bool):ℂ:=
  match t with
  | 0=>B q 0 p
  | t+1=>B q (t+1) p-B q t p

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem actualScalarStartTelescope (B:(ι×Bool)→ℕ→(κ×Bool)→ℂ)(q:ι×Bool)(p:κ×Bool)(N:ℕ):
    (∑ t∈Finset.range (N+1),signedDifference B q t p)=B q N p:=by
  induction N with
  | zero=>simp [signedDifference]
  | succ N ih=>rw [Finset.sum_range_succ,ih];simp [signedDifference]

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem actualRowStartTelescope (B:(ι×Bool)→ℕ→(κ×Bool)→ℂ)(N:ℕ):
    multistartRows (ξ:=Fin (N+1)) (fun q t p=>signedDifference B q t.val p)=
      (of fun p q=>B q N p):=by
  ext p q
  change (∑ t:Fin (N+1),signedDifference B q t.val p)=B q N p
  exact (Fin.sum_univ_eq_sum_range (fun t:ℕ=>signedDifference B q t p) (N+1)).trans (actualScalarStartTelescope B q p N)

/-- The exact signed retained row, on every draw, has its fully grouped
whole-height absolute budget bounded by the finite sum of each multistart
assignment. This does not claim independent height selection per slot. -/
theorem actualRetainedGroupedTelescope (h:κ→σ)(w:κ→ℂ)
    (B:(ι×Bool)→ℕ→(κ×Bool)→ℂ)(N:ℕ):
    heightL1 h w (of fun p q=>B q N p)≤
      ∑ t:(ι×Bool)→Fin (N+1),
        heightL1 h w (pickedRows (fun q t p=>signedDifference B q t.val p) t):=by
  classical
  rw [←actualRowStartTelescope B N]
  exact actualGroupedMultistartL1 _ _ _


end U08Rect
end
#print axioms U08Rect.actualDetMultistart
#print axioms U08Rect.actualFiberMultistart
#print axioms U08Rect.actualModeMultistart
#print axioms U08Rect.actualHeightMultistart
#print axioms U08Rect.actualGroupedMultistartL1

#print axioms U08Rect.actualScalarStartTelescope
#print axioms U08Rect.actualRowStartTelescope
#print axioms U08Rect.actualRetainedGroupedTelescope
