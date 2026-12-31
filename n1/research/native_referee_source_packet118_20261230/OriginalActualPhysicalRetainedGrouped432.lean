import Paper.Pfaffian
import OriginalGroupedHistory851
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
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



noncomputable section
namespace OriginalActualCriticalMultistartCount432
open scoped BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open Overlap.SeaMass.GroupedCharge

variable {J:Type*} [Fintype J] [DecidableEq J]

/-- Actual labelled source occurrences choose a matching start; no
unlabelled factorial or independent sampling. The empty word has max0. -/
def maxStart {N:ℕ}(t:J→Fin (N+1)):ℕ:=Finset.univ.sup (fun j=> (t j).val)

omit [DecidableEq J] in
theorem actualStartLeMax {N:ℕ}(t:J→Fin (N+1))(j:J):
    (t j).val ≤ maxStart t:=Finset.le_sup (f:=fun j=> (t j).val) (Finset.mem_univ j)

omit [DecidableEq J] in
theorem actualMaxStartBound {N:ℕ}(t:J→Fin (N+1)):maxStart t≤N:=by
  apply Finset.sup_le
  intro j _
  exact Nat.le_of_lt_succ (t j).isLt

def startFiber (N k:ℕ):Finset (J→Fin (N+1)):=
  Finset.univ.filter (fun t=>maxStart t=k)

theorem actualStartFiberCard (N k:ℕ):
    (startFiber (J:=J) N k).card≤(k+1)^Fintype.card J:=by
  classical
  let F : {t // t∈startFiber (J:=J) N k}→J→Fin (k+1) :=
    fun t j=>⟨(t.val j).val, by
      have ht: maxStart t.val=k:=(Finset.mem_filter.mp t.property).2
      have h:=actualStartLeMax t.val j
      omega⟩
  have hF : Function.Injective F:=by
    intro t u h
    apply Subtype.ext
    funext j
    apply Fin.ext
    have hh : (F t j).val=(F u j).val:=congrArg (fun z:Fin (k+1)=>z.val) (congrFun h j)
    exact hh
  have hc := Fintype.card_le_of_injective F hF
  simpa [Fintype.card_fun] using hc

/-- Actual marked source after one gauge law integration has a
largest-start envelope; finite tuple count is derived, not assumed. -/
theorem actualFiniteMultistartEnvelope (N:ℕ)(F: (J→Fin (N+1))→ℝ)(E:ℕ→ℝ)
    (hE:∀ k,0≤E k)(hF:∀ t,F t≤E (maxStart t)):
    (∑ t,F t)≤∑ k∈Finset.range (N+1), ((k+1:ℕ):ℝ)^Fintype.card J*E k:=by
  classical
  have hmaps:∀ t∈(Finset.univ:Finset (J→Fin (N+1))),maxStart t∈Finset.range (N+1):=by
    intro t _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (actualMaxStartBound t))
  rw [←Finset.sum_fiberwise_of_maps_to hmaps F]
  apply Finset.sum_le_sum
  intro k _
  change ∑ t∈startFiber (J:=J) N k,F t≤_
  calc
    _≤∑ t∈startFiber (J:=J) N k,E k:=by
      apply Finset.sum_le_sum
      intro t ht
      have h: maxStart t=k:=(Finset.mem_filter.mp ht).2
      simpa [h] using hF t
    _=((startFiber (J:=J) N k).card:ℝ)*E k:=by simp
    _≤_:=by
      apply mul_le_mul_of_nonneg_right _ (hE k)
      exact_mod_cast actualStartFiberCard (J:=J) N k

theorem actualPolynomialExpSummable (d:ℕ)(c:ℝ)(hc:0<c):
    Summable (fun k:ℕ=>((k+1:ℕ):ℝ)^d*Real.exp (-c*(k:ℝ))):=by
  have h:=Real.summable_pow_mul_exp_neg_nat_mul d hc
  have hs:Summable (fun k:ℕ=>( (k+1:ℕ):ℝ)^d*Real.exp (-c*((k+1:ℕ):ℝ))) :=
    (summable_nat_add_iff 1).2 h
  have hm:=hs.mul_left (Real.exp c)
  apply hm.congr
  intro k
  rw [mul_left_comm,←Real.exp_add]
  congr 1
  push_cast
  ring

theorem actualUniformMultistartEnvelope (N d:ℕ)(F:(J→Fin (N+1))→ℝ)(c C:ℝ)
    (hc:0<c)(hC:0≤C)
    (hF:∀ t,F t≤C*((maxStart t+1:ℕ):ℝ)^d*Real.exp (-c*(maxStart t:ℝ))):
    (∑ t,F t)≤C*∑' k:ℕ,((k+1:ℕ):ℝ)^(d+Fintype.card J)*Real.exp (-c*(k:ℝ)):=by
  classical
  let E:ℕ→ℝ:=fun k=>C*((k+1:ℕ):ℝ)^d*Real.exp (-c*(k:ℝ))
  have hE:∀ k,0≤E k:=fun k=>by dsimp [E];positivity
  apply (actualFiniteMultistartEnvelope N F E hE hF).trans
  calc
    _=C*∑ k∈Finset.range (N+1),((k+1:ℕ):ℝ)^(d+Fintype.card J)*Real.exp (-c*(k:ℝ)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [E]
      rw [pow_add]
      ring
    _≤_:=mul_le_mul_of_nonneg_left
      ((actualPolynomialExpSummable (d+Fintype.card J) c hc).sum_le_tsum _
        (fun _ _=>by positivity)) hC

variable {Ω:Type*} [MeasurableSpace Ω] {n:ℕ}[NeZero n]
/-- Literal actual same-history normalization: G_t includes the one
original gauge density and positive vacuum, and all t are finite
comparison rows on that same original draw. This integrates the
already established pointwise grouped multilinear bound. -/
theorem actualHistoryMultistartIntegrated (R:OriginalHistoryRoster Ω n)
    (β m:ℝ)(N d:ℕ)(c C:ℝ)
    (G:Ω→ℝ)(H:(J→Fin (N+1))→Ω→ℝ)
    (hZ:0<(denominator (n:=n) β m).re)
    (hc:0<c)(hC:0≤C)
    (hG:Integrable G R.drawMeasure)
    (hH:∀ t, Integrable (H t) R.drawMeasure)
    (hPoint:∀ ω,G ω≤∑ t,H t ω)
    (hCap:∀ t,(MeasureTheory.integral R.drawMeasure (H t))/(denominator (n:=n) β m).re≤
      C*((maxStart t+1:ℕ):ℝ)^d*Real.exp (-c*(maxStart t:ℝ))):
    (MeasureTheory.integral R.drawMeasure G)/(denominator (n:=n) β m).re≤
      C*∑' k:ℕ,((k+1:ℕ):ℝ)^(d+Fintype.card J)*Real.exp (-c*(k:ℝ)):=by
  classical
  calc
    _≤(MeasureTheory.integral R.drawMeasure (fun ω=>∑ t,H t ω))/(denominator (n:=n) β m).re:=
      div_le_div_of_nonneg_right
        (integral_mono hG (integrable_finsetSum _ (fun t _=>hH t)) hPoint) hZ.le
    _=∑ t,(MeasureTheory.integral R.drawMeasure (H t))/(denominator (n:=n) β m).re:=by
      rw [integral_finsetSum _ (fun t _=>hH t),Finset.sum_div]
    _≤_:=actualUniformMultistartEnvelope N d _ c C hc hC hCap

end OriginalActualCriticalMultistartCount432
end

noncomputable section
namespace ActualU08PhysicalRetained
open scoped BigOperators
open Matrix MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open Overlap.SeaMass.GroupedCharge
open U08Rect
open OriginalActualCriticalMultistartCount432
variable {Ω:Type*}[MeasurableSpace Ω] {n:ℕ}[NeZero n]
variable {ι κ σ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ][DecidableEq σ]

/-- Read the actual original centered covariance in its paired height
mode coordinates. hCov is the literal original spectral diagonalization,
not a new skew matrix in place of the physical covariance. -/
structure SpectralRead (R:OriginalHistoryRoster Ω n)(m:ℝ) where
  basis:Ω→Matrix (Slot n) (κ×Bool) ℂ
  weight:Ω→κ→ℂ
  tag:Ω→κ→σ
  hCov:∀ ω,originalCenteredCov (R.gauge ω) m=
    basis ω*weightedPair (weight ω)*(basis ω)ᵀ

/-- Each physical source row at its true matching start in the literal
original U01 Slot, with the same full auxiliary draw. -/
def rawMatrix (rows:Ω→(ι×Bool)→ℕ→Slot n→ℂ)(ω:Ω)(N:ℕ):
    Matrix (Slot n) (ι×Bool) ℂ:=fun p q=>rows ω q N p

def physicalModeRow (R:OriginalHistoryRoster Ω n)(m:ℝ)(S:SpectralRead (κ:=κ) (σ:=σ) R m)
    (rows:Ω→(ι×Bool)→ℕ→Slot n→ℂ)(ω:Ω)(q:ι×Bool)(t:ℕ)(p:κ×Bool):ℂ:=
  ∑ x:Slot n, S.basis ω x p*rows ω q t x

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
theorem actualModeReadMatrix (R:OriginalHistoryRoster Ω n)(m:ℝ)(S:SpectralRead (κ:=κ) (σ:=σ) R m)
    (rows:Ω→(ι×Bool)→ℕ→Slot n→ℂ)(ω:Ω)(N:ℕ):
    (of fun p q=>physicalModeRow R m S rows ω q N p)=
      (S.basis ω)ᵀ*rawMatrix rows ω N:=by
  ext p q
  simp [physicalModeRow,rawMatrix,Matrix.mul_apply]

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
theorem actualPhysicalCovRead (R:OriginalHistoryRoster Ω n)(m:ℝ)(S:SpectralRead (κ:=κ) (σ:=σ) R m)
    (rows:Ω→(ι×Bool)→ℕ→Slot n→ℂ)(ω:Ω)(N:ℕ):
    (rawMatrix rows ω N)ᵀ*originalCenteredCov (R.gauge ω) m*rawMatrix rows ω N=
      (of fun p q=>physicalModeRow R m S rows ω q N p)ᵀ*
      weightedPair (S.weight ω)*(of fun p q=>physicalModeRow R m S rows ω q N p):=by
  rw [S.hCov,actualModeReadMatrix,Matrix.transpose_mul,Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]


/-- In each physical raw Slot the signed comparison is taken first;
    the actual spectral frame is the same on both starts. -/
def rawStartDifference (rows:Ω→(ι×Bool)→ℕ→Slot n→ℂ)(ω:Ω)(q:ι×Bool)(t:ℕ)(x:Slot n):ℂ:=
  match t with
  | 0=>rows ω q 0 x
  | t+1=>rows ω q (t+1) x-rows ω q t x

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
theorem actualSpectralReadSignedStart (R:OriginalHistoryRoster Ω n)(m:ℝ)
    (S:SpectralRead (κ:=κ) (σ:=σ) R m)(rows:Ω→(ι×Bool)→ℕ→Slot n→ℂ)
    (ω:Ω)(q:ι×Bool)(t:ℕ)(p:κ×Bool):
    signedDifference (physicalModeRow R m S rows ω) q t p=
      ∑ x:Slot n,S.basis ω x p*rawStartDifference rows ω q t x:=by
  cases t with
  | zero=>rfl
  | succ t=>simp [signedDifference,physicalModeRow,rawStartDifference,mul_sub,Finset.sum_sub_distrib]

omit [DecidableEq σ] in
/-- Exact physical normalized whole-height grouped mode coefficients
sum to the original skew Pfaffian contraction in paired occurrence
order (the independent native U01 order/normalization proofs bind
this paired order to pfaffianOrdered). -/
theorem actualPhysicalModeSum (R:OriginalHistoryRoster Ω n)(m:ℝ)(S:SpectralRead (κ:=κ) (σ:=σ) R m)
    (rows:Ω→(ι×Bool)→ℕ→Slot n→ℂ)(ω:Ω)(N:ℕ):
    Paper.pfaffian (Equiv.refl (ι×Bool))
        ((rawMatrix rows ω N)ᵀ*originalCenteredCov (R.gauge ω) m*rawMatrix rows ω N)/
      Paper.pfaffian (Equiv.refl (ι×Bool)) (Paper.pairing (Equiv.refl (ι×Bool)))=
        (actualKeys (ι:=ι) (κ:=κ)).sum
          (modeCoeff (S.weight ω) (of fun p q=>physicalModeRow R m S rows ω q N p)):=by
  rw [actualPhysicalCovRead R m S rows ω N,actual_modeSum]

/-- Actual unmarked weight exactly once, never a new source-dependent
normalization. Positive raw mass on admissible collar supplies hVac. -/
def physicalGroupedDensity (R:OriginalHistoryRoster Ω n)(β m:ℝ)
    (S:SpectralRead (κ:=κ) (σ:=σ) R m)(rows:Ω→(ι×Bool)→ℕ→Slot n→ℂ)(N:ℕ)(ω:Ω):ℝ:=
  gaugeDensity β (R.gauge ω)*(vacuum (R.gauge ω) m).re*
    heightL1 (S.tag ω) (S.weight ω) (of fun p q=>physicalModeRow R m S rows ω q N p)

def pickedPhysicalDensity (R:OriginalHistoryRoster Ω n)(β m:ℝ)
    (S:SpectralRead (κ:=κ) (σ:=σ) R m)(rows:Ω→(ι×Bool)→ℕ→Slot n→ℂ)
    {N:ℕ}(t:(ι×Bool)→Fin (N+1))(ω:Ω):ℝ:=
  gaugeDensity β (R.gauge ω)*(vacuum (R.gauge ω) m).re*
    heightL1 (S.tag ω) (S.weight ω)
      (pickedRows (fun q t' p=>signedDifference (physicalModeRow R m S rows ω) q t'.val p) t)

/-- No independent hPoint: the actual physical grouped positive
numerator is bounded by the signed actual finite-start numerators
before integrating the true original auxiliary history. -/
theorem actualPhysicalGroupedStartPointwise (R:OriginalHistoryRoster Ω n)(β m:ℝ)
    (S:SpectralRead (κ:=κ) (σ:=σ) R m)(rows:Ω→(ι×Bool)→ℕ→Slot n→ℂ)(N:ℕ)
    (hVac:∀ ω,0≤gaugeDensity β (R.gauge ω)*(vacuum (R.gauge ω) m).re)(ω:Ω):
    physicalGroupedDensity R β m S rows N ω≤
      ∑ t:(ι×Bool)→Fin (N+1),pickedPhysicalDensity R β m S rows t ω:=by
  unfold physicalGroupedDensity pickedPhysicalDensity
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (actualRetainedGroupedTelescope (S.tag ω) (S.weight ω) (physicalModeRow R m S rows ω) N)
    (hVac ω)

/-- Actual same-law normalized absolute critical grouped source. All
finite signed comparison caps hCap are actual original measured
source estimates, not abstract source replacement. The pointwise
multistart and maximum-tuple uniform summation are derived. -/
theorem actualPhysicalGroupedUniform (R:OriginalHistoryRoster Ω n)(β m:ℝ)
    (S:SpectralRead (κ:=κ) (σ:=σ) R m)(rows:Ω→(ι×Bool)→ℕ→Slot n→ℂ)
    (N d:ℕ)(c C:ℝ)
    (hZ:0<(denominator (n:=n) β m).re)(hc:0<c)(hC:0≤C)
    (hVac:∀ ω,0≤gaugeDensity β (R.gauge ω)*(vacuum (R.gauge ω) m).re)
    (hG:Integrable (physicalGroupedDensity R β m S rows N) R.drawMeasure)
    (hH:∀ t:(ι×Bool)→Fin (N+1),Integrable (pickedPhysicalDensity R β m S rows t) R.drawMeasure)
    (hCap:∀ t:(ι×Bool)→Fin (N+1),
      (MeasureTheory.integral R.drawMeasure (pickedPhysicalDensity R β m S rows t))/(denominator (n:=n) β m).re≤
      C*((maxStart t+1:ℕ):ℝ)^d*Real.exp (-c*(maxStart t:ℝ))):
    (MeasureTheory.integral R.drawMeasure (physicalGroupedDensity R β m S rows N))/(denominator (n:=n) β m).re≤
      C*∑' k:ℕ,((k+1:ℕ):ℝ)^(d+Fintype.card (ι×Bool))*Real.exp (-c*(k:ℝ)):=by
  exact actualHistoryMultistartIntegrated R β m N d c C
    (physicalGroupedDensity R β m S rows N) (fun t=>pickedPhysicalDensity R β m S rows t)
    hZ hc hC hG hH (actualPhysicalGroupedStartPointwise R β m S rows N hVac) hCap

end ActualU08PhysicalRetained
end
#print axioms ActualU08PhysicalRetained.actualModeReadMatrix
#print axioms ActualU08PhysicalRetained.actualPhysicalCovRead
#print axioms ActualU08PhysicalRetained.actualPhysicalModeSum
#print axioms ActualU08PhysicalRetained.actualPhysicalGroupedStartPointwise
#print axioms ActualU08PhysicalRetained.actualPhysicalGroupedUniform

#print axioms ActualU08PhysicalRetained.actualSpectralReadSignedStart

open Matrix Equiv
open scoped BigOperators
noncomputable section
namespace U08Norm
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact literal paired skew matrix in author Paper.pairing. -/
def pairedJ (e : ι × Bool ≃ ι × Bool) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  Matrix.of fun p q =>
    if (e.symm p).1=(e.symm q).1 then (if (e.symm p).2=(e.symm q).2 then 0 else if (e.symm q).2 then 1 else -1) else 0

omit [Fintype ι] in
theorem pairedJ_apply (e : ι × Bool ≃ ι × Bool) (x y : ι × Bool) :
    pairedJ e (e x) (e y) =
      if x.1=y.1 then (if x.2=y.2 then 0 else if y.2 then 1 else -1) else 0 := by
  simp [pairedJ]

/-- Exact literal body of author Paper.pfaffian at this paired index. -/
def signedPairSum (e : ι × Bool ≃ ι × Bool) (A : Matrix (ι × Bool) (ι × Bool) ℂ) : ℂ :=
  ∑ s : Perm (ι × Bool), (Perm.sign s : ℤ) * ∏ i, A (e (s (i,false))) (e (s (i,true)))

def Blocked (s : Perm (ι × Bool)) : Prop :=
  ∀ i, (s (i,false)).1 = (s (i,true)).1

instance blockedDecidable : DecidablePred (Blocked (ι := ι)) :=
  fun s => inferInstanceAs (Decidable (∀ i, (s (i,false)).1 = (s (i,true)).1))

def mkBlocked (p : Perm ι) (q : ι → Perm Bool) : {s : Perm (ι × Bool) // Blocked s} :=
  ⟨(Equiv.prodCongrLeft fun _ : Bool => p)*(Equiv.prodCongrRight q), fun _ => rfl⟩

omit [DecidableEq ι] in
theorem mkBlocked_bij : Function.Bijective (fun x : Perm ι × (ι → Perm Bool) => mkBlocked x.1 x.2) := by
  classical
  constructor
  · intro ⟨p,q⟩ ⟨p',q'⟩ h
    have h' := congrArg Subtype.val h
    refine Prod.ext ?_ ?_
    · ext i
      exact congrArg Prod.fst (Equiv.congr_fun h' (i,false))
    · funext i
      ext b
      exact congrArg Prod.snd (Equiv.congr_fun h' (i,b))
  · rintro ⟨s,h⟩
    have hs : ∀ i b, s (i,b)=((s (i,false)).1,(s (i,b)).2) := by
      intro i b; cases b
      · rfl
      · exact Prod.ext (h i).symm rfl
    have inj : Function.Injective fun i => (s (i,false)).1 := by
      intro i j hij
      have ne : (s (i,false)).2≠(s (i,true)).2 := fun q => by
        have hh := s.injective (Prod.ext (h i) q)
        exact Bool.false_ne_true (congrArg Prod.snd hh)
      have z : (s (j,false)).2=(s (i,false)).2 ∨ (s (j,false)).2=(s (i,true)).2 := by
        revert ne; generalize (s (i,false)).2=a; generalize (s (i,true)).2=b; generalize (s (j,false)).2=c
        revert a b c; decide
      rcases z with q | q
      · have hh := s.injective (a₁:=(j,false)) (a₂:=(i,false)) (Prod.ext hij.symm q)
        exact (congrArg Prod.fst hh).symm
      · have hh := s.injective (a₁:=(j,false)) (a₂:=(i,true)) (Prod.ext (hij.symm.trans (h i)) q)
        exact (congrArg Prod.fst hh).symm
    let p : Perm ι := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
    have flip : ∀ i, Function.Injective fun b => (s (i,b)).2 := by
      intro i a b hab
      have hh := s.injective (a₁:=(i,a)) (a₂:=(i,b)) (by rw [hs i a,hs i b]; exact Prod.ext rfl hab)
      exact congrArg Prod.snd hh
    let q : ι → Perm Bool := fun i => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (flip i))
    refine ⟨(p,q),Subtype.ext ?_⟩
    apply Equiv.ext
    rintro ⟨i,b⟩
    exact (hs i b).symm

theorem blocked_count : Fintype.card {s : Perm (ι × Bool) // Blocked s} =
    2^(Fintype.card ι) * Nat.factorial (Fintype.card ι) := by
  classical
  rw [← Fintype.card_congr (Equiv.ofBijective _ (mkBlocked_bij (ι := ι)))]
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,Fintype.card_perm]
  simp [mul_comm]

theorem blocked_term (e : ι × Bool ≃ ι × Bool) (s : Perm (ι × Bool)) :
    ((Perm.sign s : ℤ):ℂ)*∏ i, pairedJ e (e (s (i,false))) (e (s (i,true))) =
      if Blocked s then 1 else 0 := by
  by_cases h : Blocked s
  · rw [if_pos h]
    obtain ⟨⟨p,q⟩,hz⟩ := (mkBlocked_bij (ι := ι)).2 ⟨s,h⟩
    have hs := congrArg Subtype.val hz
    change (Equiv.prodCongrLeft fun _ : Bool => p)*(Equiv.prodCongrRight q)=s at hs
    rw [← hs,Perm.sign_mul,Perm.sign_prodCongrLeft,Perm.sign_prodCongrRight]
    simp
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [pairedJ_apply,if_pos rfl]
    generalize q i=t
    have ht : t=1 ∨ t=Equiv.swap false true := by revert t; decide
    rcases ht with rfl | rfl <;> simp
  · rw [if_neg h]
    unfold Blocked at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [pairedJ_apply,if_neg hi]),mul_zero]

theorem pf_pair_count :
    signedPairSum (Equiv.refl (ι × Bool)) (pairedJ (Equiv.refl (ι × Bool))) =
      (2:ℂ)^(Fintype.card ι) * (Nat.factorial (Fintype.card ι):ℂ) := by
  classical
  unfold signedPairSum
  simp_rw [blocked_term]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter (Blocked (ι := ι))).card =
      Fintype.card {s : Perm (ι × Bool) // Blocked s} := by
    rw [Fintype.card_subtype]
  rw [hcard,blocked_count]
  push_cast
  rfl

end U08Norm

open Matrix Equiv
open scoped BigOperators
noncomputable section
namespace U08OrigOrder
open XuGap.ActualFiniteSU2OverlapU01

/-- Exact literal body of author Paper.pfaffian, specialized to this paired order. -/
def pairedPermSum (r : ℕ) (e : Fin r × Bool ≃ Fin (2*r))
    (A : Matrix (Fin (2*r)) (Fin (2*r)) ℂ) : ℂ :=
  ∑ s : Perm (Fin r × Bool), (Perm.sign s : ℤ) *
    ∏ i, A (e (s (i,false))) (e (s (i,true)))

def pairOrder (r : ℕ) : Fin r × Bool ≃ Fin (2*r) :=
  ((Equiv.prodCongr (Equiv.refl (Fin r)) finTwoEquiv.symm).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm r 2))

theorem pairOrder_false (r : ℕ) (i : Fin r) : (pairOrder r (i,false)).val = 2*i.val := by
  simp [pairOrder,finProdFinEquiv,finTwoEquiv]

theorem pairOrder_true (r : ℕ) (i : Fin r) : (pairOrder r (i,true)).val = 2*i.val+1 := by
  simp [pairOrder,finProdFinEquiv,finTwoEquiv,Nat.add_comm]

theorem ordered_normalization (r : ℕ) (A : Matrix (Fin (2*r)) (Fin (2*r)) ℂ) :
    pfaffianOrdered (2*r) A =
      pairedPermSum r (pairOrder r) A / ((2:ℂ)^r*(Nat.factorial r:ℂ)) := by
  classical
  cases r with
  | zero =>
    simp [pfaffianOrdered,orderedWord,pairedPermSum]
  | succ r =>
    have hn : 2*(r+1) ≠ 0 := by omega
    have ht : 0 ≤ 2*(r+1) ∧ (2*(r+1)-0)%2=0 := ⟨by omega,by omega⟩
    have hd : (2*(r+1)-0)/2=r+1 := by omega
    unfold pfaffianOrdered orderedWord pairedPermSum
    rw [dif_neg hn,if_pos ht]
    simp only [hd,Fin.prod_univ_zero,mul_one]
    congr 1
    rw [← ((pairOrder (r+1)).permCongr).sum_comp]
    apply Finset.sum_congr rfl
    intro s _
    rw [Equiv.Perm.sign_permCongr]
    apply congrArg (fun z : ℂ => ((Perm.sign s : ℤ):ℂ) * z)
    rw [← ((finCongr hd).symm).prod_comp]
    refine Finset.prod_congr rfl ?_
    intro i _
    have h0 : 2*i.val < 2*(r+1) := by have := i.isLt; omega
    have h1 : 2*i.val + 1 < 2*(r+1) := by have := i.isLt; omega
    have e0 : (⟨(0+2*i.val)%(2*(r+1)),Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩ : Fin (2*(r+1))) =
        pairOrder (r+1) (i,false) := by
      apply Fin.ext
      simp [Nat.mod_eq_of_lt h0,pairOrder_false]
    have e1 : (⟨(0+2*i.val+1)%(2*(r+1)),Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩ : Fin (2*(r+1))) =
        pairOrder (r+1) (i,true) := by
      apply Fin.ext
      simp [Nat.mod_eq_of_lt h1,pairOrder_true]
    simp only [finCongr_symm_apply_coe]
    rw [e0,e1]
    simp


end U08OrigOrder

namespace ActualU08PhysicalRetained
open scoped BigOperators
open Matrix Equiv MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open Overlap.SeaMass.GroupedCharge U08Rect U08OrigOrder U08Norm
noncomputable section

theorem actualNativeOrderedNormalization (r:ℕ)(A:Matrix (Fin r×Bool) (Fin r×Bool) ℂ):
    pfaffianOrdered (2*r) (of fun i j=>A ((pairOrder r).symm i) ((pairOrder r).symm j))=
      Paper.pfaffian (Equiv.refl (Fin r×Bool)) A/
      Paper.pfaffian (Equiv.refl (Fin r×Bool)) (Paper.pairing (Equiv.refl (Fin r×Bool))) :=by
  rw [ordered_normalization]
  have h:pairedPermSum r (pairOrder r) (of fun i j=>A ((pairOrder r).symm i) ((pairOrder r).symm j))=
      Paper.pfaffian (Equiv.refl (Fin r×Bool)) A:=by
    simp [pairedPermSum,Paper.pfaffian]
  rw [h]
  have hn:Paper.pfaffian (Equiv.refl (Fin r×Bool)) (Paper.pairing (Equiv.refl (Fin r×Bool)))=
      (2:ℂ)^r*(Nat.factorial r:ℂ):=by
    change U08Norm.signedPairSum (Equiv.refl (Fin r×Bool)) (U08Norm.pairedJ (Equiv.refl (Fin r×Bool))) = _
    simpa using (pf_pair_count (ι:=Fin r))
  rw [hn]

variable {Ω:Type*}[MeasurableSpace Ω] {n:ℕ}[NeZero n]
variable {κ σ:Type*}[Fintype κ][DecidableEq κ]

/-- The literal physical U01 ordered Pfaffian (not merely a separate
unnormalised paired polynomial) is the sum of the whole mode-subset
coefficients on this very original physical history. -/
theorem actualNativePhysicalModeSum (R:OriginalHistoryRoster Ω n)(m:ℝ)
    (S:SpectralRead (κ:=κ) (σ:=σ) R m)(r:ℕ)(rows:Ω→(Fin r×Bool)→ℕ→Slot n→ℂ)(ω:Ω)(N:ℕ):
    pfaffianOrdered (2*r) (of fun i j=>
        ((rawMatrix rows ω N)ᵀ*originalCenteredCov (R.gauge ω) m*rawMatrix rows ω N)
          ((pairOrder r).symm i) ((pairOrder r).symm j))=
        (actualKeys (ι:=Fin r) (κ:=κ)).sum
          (modeCoeff (S.weight ω) (of fun p q=>physicalModeRow R m S rows ω q N p)):=by
  rw [actualNativeOrderedNormalization r]
  exact actualPhysicalModeSum R m S rows ω N

end
end ActualU08PhysicalRetained
#print axioms ActualU08PhysicalRetained.actualNativeOrderedNormalization
#print axioms ActualU08PhysicalRetained.actualNativePhysicalModeSum
