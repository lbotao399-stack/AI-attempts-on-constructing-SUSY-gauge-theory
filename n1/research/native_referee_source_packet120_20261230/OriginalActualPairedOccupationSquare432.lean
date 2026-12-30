import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Paper.Pfaffian
import Mathlib.Analysis.Matrix.Order

/-! Actual paired-height quaternionic Gram Pfaffian, with literal author
paired order and positive CFC root. This re-proves the relevant old U02
Gram identity in 4.32 without pretending old 4.19 APIs. -/
namespace OriginalActualPairedGram432
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Equiv
noncomputable section
variable {r:ℕ}
abbrev PIndex (r:ℕ):=Fin r×Bool
abbrev QMat (r:ℕ):=Matrix (PIndex r) (PIndex r) ℂ

def Jstd (r:ℕ):QMat r:=Paper.pairing (Equiv.refl (PIndex r))

theorem actualJ_square : Jstd r*Jstd r= -(1:QMat r):=by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases b <;> cases d
  all_goals simp [Jstd,Paper.pairing,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  all_goals first | rfl | split_ifs; simp_all
  all_goals simp

theorem actualJ_transpose : (Jstd r)ᵀ= -Jstd r:=by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases h:a=c
  · subst c
    cases b <;> cases d <;> simp [Jstd,Paper.pairing]
  · cases b <;> cases d <;> simp [Jstd,Paper.pairing,h,Ne.symm h]

theorem actualJ_real : (Jstd r).map star=Jstd r:=by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases b <;> cases d <;> by_cases h:a=c <;> simp [Jstd,Paper.pairing,h]

theorem actualJ_adjoint : (Jstd r)ᴴ= -Jstd r:=by
  change ((Jstd r).map star)ᵀ=_
  rw [actualJ_real,actualJ_transpose]

theorem actualJ_unitary_left : (Jstd r)ᴴ*Jstd r=1:=by
  rw [actualJ_adjoint,neg_mul,actualJ_square,neg_neg]

theorem actualJ_unitary_right : Jstd r*(Jstd r)ᴴ=1:=by
  rw [actualJ_adjoint,mul_neg,actualJ_square,neg_neg]

def qTransform (A:QMat r):QMat r:=Jstd r*A.map star*(Jstd r)ᴴ
theorem actualQ_mul (A B:QMat r):qTransform (A*B)=qTransform A*qTransform B:=by
  unfold qTransform
  have hm:(A*B).map star=A.map star*B.map star := by
    exact Matrix.map_mul (L:=A) (M:=B) (f:=starRingEnd ℂ)
  rw [hm]
  calc
    _=Jstd r*A.map star*((Jstd r)ᴴ*Jstd r)*B.map star*(Jstd r)ᴴ:=by rw [actualJ_unitary_left,mul_one];noncomm_ring
    _=_:=by noncomm_ring

theorem actualQ_star (A:QMat r):qTransform Aᴴ=(qTransform A)ᴴ:=by
  unfold qTransform
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have h:(Aᴴ).map star=(A.map star)ᴴ:=by ext i j;simp
  rw [h]
  exact mul_assoc _ _ _

theorem actualQ_psd (A:QMat r)(h:A.PosSemidef):(qTransform A).PosSemidef:=by
  unfold qTransform
  have ha:A.map star=Aᵀ:=by
    calc
      _=(Aᴴ)ᵀ:=rfl
      _=Aᵀ:=by rw [h.isHermitian]
  rw [ha]
  exact h.transpose.mul_mul_conjTranspose_same (Jstd r)

theorem actualQ_relation (A:QMat r)(h:qTransform A=A):A*Jstd r=Jstd r*A.map star:=by
  calc
    _=qTransform A*Jstd r:=by rw [h]
    _=_:=by unfold qTransform;rw [mul_assoc _ (Jstd r)ᴴ (Jstd r),actualJ_unitary_left,mul_one]

theorem actualQ_sqrt (A:QMat r)(h:A.PosSemidef)(hq:qTransform A=A):
    qTransform (CFC.sqrt A)=CFC.sqrt A:=by
  have hs:(CFC.sqrt A).PosSemidef:=(CFC.sqrt_nonneg A).posSemidef
  have hqps:0≤qTransform (CFC.sqrt A):=(actualQ_psd _ hs).nonneg
  symm
  apply (CFC.sqrt_eq_iff A (qTransform (CFC.sqrt A)) h.nonneg hqps).2
  rw [←actualQ_mul,←pow_two,CFC.sq_sqrt A,hq]

def pairedPf (A:QMat r):ℂ:=
  Paper.pfaffian (Equiv.refl (PIndex r)) A /
    Paper.pfaffian (Equiv.refl (PIndex r)) (Jstd r)

theorem actualPairedPf_J : pairedPf (Jstd r)=1:=by
  unfold pairedPf Jstd
  exact div_self (Paper.pfaffian_pairing _)

theorem actualPairedPf_congr (A T:QMat r):pairedPf (Tᵀ*A*T)=T.det*pairedPf A:=by
  unfold pairedPf
  rw [Paper.pfaffian_congr,mul_div_assoc]

theorem actualHermitianPairedGramRoot (G:QMat r)(h:G.PosSemidef)(hq:qTransform G=G):
    pairedPf (G*Jstd r)=(CFC.sqrt G).det:=by
  let S:=CFC.sqrt G
  have hS:S.PosSemidef:=(CFC.sqrt_nonneg G).posSemidef
  have hSq:qTransform S=S:=actualQ_sqrt G h hq
  have hSS:S*S=G:=by simpa [S,pow_two] using CFC.sq_sqrt G
  have hs:S.map star=Sᵀ:=by
    calc
      _=(Sᴴ)ᵀ:=rfl
      _=Sᵀ:=by rw [hS.isHermitian]
  have hrel:S*Jstd r=Jstd r*Sᵀ:=by
    rw [←hs]
    exact actualQ_relation S hSq
  have he:S*Jstd r*Sᵀ=G*Jstd r:=by rw [mul_assoc,←hrel,←mul_assoc,hSS]
  have hh:=actualPairedPf_congr (Jstd r) Sᵀ
  rw [Matrix.transpose_transpose,he,Matrix.det_transpose,actualPairedPf_J,mul_one] at hh
  exact hh

theorem actualHermitianPairedGramNonneg (G:QMat r)(h:G.PosSemidef)(hq:qTransform G=G):
    0≤pairedPf (G*Jstd r):=by
  rw [actualHermitianPairedGramRoot G h hq]
  exact ((CFC.sqrt_nonneg G).posSemidef).det_nonneg

theorem actualHermitianPairedGramSquare (G:QMat r)(h:G.PosSemidef)(hq:qTransform G=G):
    pairedPf (G*Jstd r)^2=G.det:=by
  rw [actualHermitianPairedGramRoot G h hq,pow_two,←Matrix.det_mul,←pow_two,CFC.sq_sqrt G]

theorem actualQ_map_involutive (A:QMat r):(A.map star).map star=A:=by
  ext i j
  exact star_star _

theorem actualQuaternionUnitarySymplectic (A:QMat r)(h:qTransform A=A)(hu:Aᴴ*A=1):
    Aᵀ*Jstd r*A=Jstd r:=by
  have hh:=congrArg (fun B:QMat r=>B.map (starRingEnd ℂ)) (actualQ_relation A h)
  simp only [Matrix.map_mul] at hh
  change A.map star*(Jstd r).map star=(Jstd r).map star*(A.map star).map star at hh
  rw [actualJ_real,actualQ_map_involutive] at hh
  have hbar:=congrArg (fun B:QMat r=>B.map (starRingEnd ℂ)) hu
  simp only [Matrix.map_mul] at hbar
  have ht:(Aᴴ).map (starRingEnd ℂ)=Aᵀ:=by ext i j;simp
  have ho:((1:QMat r).map (starRingEnd ℂ))=1:=by ext i j;simp [Matrix.one_apply]
  rw [ht,ho] at hbar
  change Aᵀ*A.map star=1 at hbar
  calc
    _=Aᵀ*(Jstd r*A):=mul_assoc _ _ _
    _=Aᵀ*(A.map star*Jstd r):=by rw [hh]
    _=(Aᵀ*A.map star)*Jstd r:=by rw [mul_assoc]
    _=Jstd r:=by rw [hbar,one_mul]

theorem actualQuaternionUnitaryDet (A:QMat r)(h:qTransform A=A)(hu:Aᴴ*A=1):
    A.det=1:=by
  have hh:=actualPairedPf_congr (Jstd r) A
  rw [actualQuaternionUnitarySymplectic A h hu,actualPairedPf_J,mul_one] at hh
  exact hh.symm

theorem actualQuaternionDetNonneg (A:QMat r)(h:qTransform A=A):0≤A.det:=by
  by_cases hz:A.det=0
  · rw [hz]
  · let G:=Aᴴ*A
    have hG:G.PosSemidef:=Matrix.posSemidef_conjTranspose_mul_self A
    let S:=CFC.sqrt G
    have hS:S.PosSemidef:=(CFC.sqrt_nonneg G).posSemidef
    have hSS:S*S=G:=by simpa [S,pow_two] using CFC.sq_sqrt G
    have hGq:qTransform G=G:=by
      unfold G
      rw [actualQ_mul,actualQ_star,h]
    have hSq:qTransform S=S:=actualQ_sqrt G hG hGq
    have hGdet:G.det≠0:=by
      unfold G
      rw [Matrix.det_mul,Matrix.det_conjTranspose]
      exact mul_ne_zero (star_ne_zero.mpr hz) hz
    have hSd:S.det≠0:=by
      intro hzero
      apply hGdet
      rw [←hSS,Matrix.det_mul,hzero,zero_mul]
    have hSu:IsUnit S.det:=hSd.isUnit
    let U:=A*S⁻¹
    have hUS:U*S=A:=by
      unfold U
      rw [mul_assoc,Matrix.nonsing_inv_mul S hSu,mul_one]
    have hUq:qTransform U=U:=by
      have hh:=congrArg qTransform hUS
      rw [actualQ_mul,hSq,h] at hh
      have he:qTransform U*S=U*S:=hh.trans hUS.symm
      have hzz:=congrArg (fun B:QMat r=>B*S⁻¹) he
      simpa only [mul_assoc,Matrix.mul_nonsing_inv S hSu,mul_one] using hzz
    have hUu:Uᴴ*U=1:=by
      have hh:=congrArg (fun B:QMat r=>Bᴴ*B) hUS
      change (U*S)ᴴ*(U*S)=G at hh
      rw [Matrix.conjTranspose_mul,hS.isHermitian,←hSS] at hh
      have he:S*(Uᴴ*U)*S=S*S:=by
        calc
          _=(S*Uᴴ)*(U*S):=by noncomm_ring
          _=_:=hh
      have hzz:=congrArg (fun B:QMat r=>S⁻¹*B*S⁻¹) he
      calc
        Uᴴ*U=(S⁻¹*S)*(Uᴴ*U)*(S*S⁻¹):=by rw [Matrix.nonsing_inv_mul S hSu,Matrix.mul_nonsing_inv S hSu,one_mul,mul_one]
        _=S⁻¹*(S*(Uᴴ*U)*S)*S⁻¹:=by noncomm_ring
        _=S⁻¹*(S*S)*S⁻¹:=hzz
        _=1:=by rw [←mul_assoc S⁻¹ S S,Matrix.nonsing_inv_mul S hSu,one_mul,Matrix.mul_nonsing_inv S hSu]
    have hd:U.det=1:=actualQuaternionUnitaryDet U hUq hUu
    rw [←hUS,Matrix.det_mul,hd,one_mul]
    exact hS.det_nonneg

theorem actualPairedCompleteMinor (A:QMat r)(hA:qTransform A=A):
    pairedPf ((Aᴴ*A)*Jstd r)=A.det:=by
  have hG:(Aᴴ*A).PosSemidef:=Matrix.posSemidef_conjTranspose_mul_self A
  have hGq:qTransform (Aᴴ*A)=Aᴴ*A:=by rw [actualQ_mul,actualQ_star,hA]
  have h0:=actualHermitianPairedGramNonneg _ hG hGq
  have h1:=actualQuaternionDetNonneg A hA
  have hs:=actualHermitianPairedGramSquare _ hG hGq
  rw [Matrix.det_mul,Matrix.det_conjTranspose] at hs
  have hr:star A.det=A.det:=by
    have hh:=Complex.nonneg_iff.mp h1
    apply Complex.ext <;> simp [hh.2.symm]
  rw [hr,←pow_two] at hs
  have he:=sq_eq_sq_iff_eq_or_eq_neg.mp hs
  rcases he with he|he
  · exact he
  · have hz:pairedPf ((Aᴴ*A)*Jstd r)=0:=le_antisymm (he ▸ neg_nonpos.mpr h1) h0
    rw [hz] at he⊢
    exact (neg_eq_zero.mp he.symm).symm

end
end OriginalActualPairedGram432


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

namespace OriginalActualPairedGram432
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Equiv U08Rect
noncomputable section
variable {r m:ℕ}
abbrev QRows (m r:ℕ):=Matrix (PIndex m) (PIndex r) ℂ
def QRect (W:QRows m r):Prop:=W*Jstd r=Jstd m*W.map star

def samePairDiagonal (w:Fin m→ℝ):QMat m:=diagonal fun p=>(w p.1:ℂ)

theorem actualPairedWeight (w:Fin m→ℝ):
    samePairDiagonal w*Jstd m=weightedPair (fun i=> (w i:ℂ)):=by
  ext ⟨i,b⟩ ⟨j,c⟩
  rw [samePairDiagonal,Matrix.diagonal_mul]
  by_cases h:i=j
  · subst j
    cases b <;> cases c <;> simp [Jstd,Paper.pairing,weightedPair]
  · simp [Jstd,Paper.pairing,weightedPair,h]

theorem actualPairedWeightSkew (w:Fin m→ℝ):
    (weightedPair (fun i=>(w i:ℂ)))ᵀ= -weightedPair (fun i=>(w i:ℂ)):=by
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases h:i=j
  · subst j
    cases b <;> cases c <;> simp [weightedPair]
  · simp [weightedPair,h,Ne.symm h]

def weightedGram (W:QRows m r)(w:Fin m→ℝ):QMat r:=Wᴴ*samePairDiagonal w*W

theorem actualWeightedGramPSD (W:QRows m r)(w:Fin m→ℝ)(hw:∀i,0≤w i):
    (weightedGram W w).PosSemidef:=by
  have hD:(samePairDiagonal w).PosSemidef:=Matrix.posSemidef_diagonal_iff.mpr
    (fun p=>Complex.nonneg_iff.mpr ⟨by simpa using hw p.1,by simp⟩)
  unfold weightedGram
  exact hD.conjTranspose_mul_mul_same W

theorem actualGramPairedRead (W:QRows m r)(w:Fin m→ℝ)(hW:QRect W):
    weightedGram W w*Jstd r=(W.map star)ᵀ*weightedPair (fun i=>(w i:ℂ))*(W.map star):=by
  unfold weightedGram
  rw [←actualPairedWeight]
  change Wᴴ*samePairDiagonal w*W*Jstd r=Wᴴ*(samePairDiagonal w*Jstd m)*W.map star
  rw [Matrix.mul_assoc (Wᴴ*samePairDiagonal w) W (Jstd r), hW]
  simp only [Matrix.mul_assoc]

theorem actualWeightedGramQuaternion (W:QRows m r)(w:Fin m→ℝ)
    (hw:∀i,0≤w i)(hW:QRect W):qTransform (weightedGram W w)=weightedGram W w:=by
  let G:=weightedGram W w
  have hG:G.PosSemidef:=actualWeightedGramPSD W w hw
  have hGJ:(G*Jstd r)ᵀ= -(G*Jstd r):=by
    change (weightedGram W w*Jstd r)ᵀ=_
    rw [actualGramPairedRead W w hW, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose,actualPairedWeightSkew]
    simp [Matrix.mul_assoc]
  have hrel:G*Jstd r=Jstd r*G.map star:=by
    have hh:G.map star=Gᵀ:=by
      calc
        _=(Gᴴ)ᵀ:=rfl
        _=Gᵀ:=by rw [hG.isHermitian]
    rw [hh]
    rw [Matrix.transpose_mul,actualJ_transpose,neg_mul,neg_inj] at hGJ
    exact hGJ.symm
  change qTransform G=G
  unfold qTransform
  rw [←hrel,mul_assoc,actualJ_unitary_right,mul_one]

theorem actualWeightedGramModeSum (W:QRows m r)(w:Fin m→ℝ)(hW:QRect W):
    pairedPf (weightedGram W w*Jstd r)=
      (actualKeys (ι:=Fin r) (κ:=Fin m)).sum (modeCoeff (fun i=>(w i:ℂ)) (W.map star)):=by
  rw [actualGramPairedRead W w hW]
  exact actual_modeSum _ _

/-- A whole paired column restriction is quaternionic. No assertion
    about an arbitrary independent complex slot restriction. -/
theorem actualPairedRestrictionRelation (W:QRows m r)(hW:QRect W)(e:Fin r↪Fin m):
    qTransform (restrictedMatrix e W)=restrictedMatrix e W:=by
  have hr:restrictedMatrix e W*Jstd r=Jstd r*(restrictedMatrix e W).map star:=by
    ext ⟨i,b⟩ ⟨j,c⟩
    have hh:=congrFun (congrFun hW (e i,b)) (j,c)
    cases b <;> cases c <;>
      simpa [Jstd,Paper.pairing,restrictedMatrix,Matrix.mul_apply,Fintype.sum_prod_type] using hh
  unfold qTransform
  rw [←hr,mul_assoc,actualJ_unitary_right,mul_one]

theorem actualConjugateQRect (W:QRows m r)(hW:QRect W):QRect (W.map star):=by
  have hh:=congrArg (fun B:QRows m r=>B.map (starRingEnd ℂ)) hW
  change (W*Jstd r).map (starRingEnd ℂ)=(Jstd m*W.map star).map (starRingEnd ℂ) at hh
  simp only [Matrix.map_mul] at hh
  change W.map star*(Jstd r).map star=(Jstd m).map star*(W.map star).map star at hh
  rw [actualJ_real,actualJ_real] at hh
  exact hh

theorem actualWeightedModeCoefficientNonneg (W:QRows m r)(w:Fin m→ℝ)
    (hW:QRect W)(hw:∀i,0≤w i){A:Finset (PIndex m)}
    (hA:A∈actualKeys (ι:=Fin r) (κ:=Fin m)):
    0≤ modeCoeff (fun i=>(w i:ℂ)) (W.map star) A:=by
  obtain ⟨e,_,he⟩:=actual_modeCoeff (fun i=>(w i:ℂ)) (W.map star) hA
  rw [he]
  apply mul_nonneg
  · exact actualQuaternionDetNonneg _ (actualPairedRestrictionRelation _ (actualConjugateQRect W hW) e)
  · exact Finset.prod_nonneg (fun i _=>Complex.nonneg_iff.mpr ⟨by simpa using hw (e i),by simp⟩)

end
end OriginalActualPairedGram432

namespace OriginalActualPairedGram432
open scoped Matrix BigOperators ComplexOrder
open Matrix Equiv U08Rect
noncomputable section
variable {r m:ℕ}

def modeRepresentative (A:{A:Finset (PIndex m)// A∈actualKeys (ι:=Fin r) (κ:=Fin m)}):Fin r↪Fin m:=
  Classical.choose (actual_modeCoeff (fun _=>1) (0:Matrix (PIndex m) (PIndex r) ℂ) A.property)

theorem actualModeRepresentativeKey (A:{A:Finset (PIndex m)// A∈actualKeys (ι:=Fin r) (κ:=Fin m)}):
    A.val=embeddingKey (modeRepresentative A):=
  (Classical.choose_spec (actual_modeCoeff (fun _=>1) (0:Matrix (PIndex m) (PIndex r) ℂ) A.property)).1

def modeD (W:QRows m r)(A:Finset (PIndex m)):ℝ:=
  (modeCoeff (fun _=>1) (W.map star) A).re

def modeMoment (w:Fin m→ℝ)(A:{A:Finset (PIndex m)// A∈actualKeys (ι:=Fin r) (κ:=Fin m)}):ℝ:=
  ∏ i:Fin r,w (modeRepresentative A i)

theorem actualModeRepresentativeCoeff (W:QRows m r)(w:Fin m→ℝ)
    (A:{A:Finset (PIndex m)// A∈actualKeys (ι:=Fin r) (κ:=Fin m)}):
    modeCoeff (fun i=>(w i:ℂ)) (W.map star) A.val=
      det (restrictedMatrix (modeRepresentative A) (W.map star))* (modeMoment w A:ℂ):=by
  rw [actualModeRepresentativeKey A,modeCoeff,← modeFiber_key]
  unfold fiberTerm
  rw [normalized_modeFiber_coeff]
  unfold modeMoment
  push_cast
  rfl

theorem actualModeDNonneg (W:QRows m r)(hW:QRect W)
    (A:{A:Finset (PIndex m)// A∈actualKeys (ι:=Fin r) (κ:=Fin m)}):
    0 ≤ modeD W A.val:=by
  have h:=actualWeightedModeCoefficientNonneg W (fun _=>1) hW (fun _=>zero_le_one) A.property
  exact (Complex.nonneg_iff.mp (by simpa using h)).1

theorem actualModeMomentOne
    (A:{A:Finset (PIndex m)// A∈actualKeys (ι:=Fin r) (κ:=Fin m)}):
    modeMoment (fun _=>1) A=1:=by simp [modeMoment]

theorem actualModeMomentSquare (w:Fin m→ℝ)
    (A:{A:Finset (PIndex m)// A∈actualKeys (ι:=Fin r) (κ:=Fin m)}):
    modeMoment (fun i=>w i^2) A=(modeMoment w A)^2:=by
  simp [modeMoment,pow_two,Finset.prod_mul_distrib]

theorem actualModeMomentWeightedPf (W:QRows m r)(w:Fin m→ℝ)(hW:QRect W):
    (pairedPf (weightedGram W w*Jstd r)).re=
      ∑ A∈(actualKeys (ι:=Fin r) (κ:=Fin m)).attach,modeD W A.val*modeMoment w A:=by
  rw [actualWeightedGramModeSum W w hW]
  rw [Complex.re_sum]
  rw [←Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro A _
  rw [actualModeRepresentativeCoeff W w A]
  unfold modeD
  have hh:=actualModeRepresentativeCoeff W (fun _=>1) A
  rw [actualModeMomentOne,Complex.ofReal_one,mul_one] at hh
  rw [hh]
  simp [Complex.mul_re]

theorem actualWeightedGramMomentInterpolation (W:QRows m r)(w:Fin m→ℝ)(hW:QRect W):
    (pairedPf (weightedGram W w*Jstd r)).re^2 ≤
      (pairedPf (weightedGram W (fun _=>1)*Jstd r)).re*
      (pairedPf (weightedGram W (fun i=>w i^2)*Jstd r)).re:=by
  rw [actualModeMomentWeightedPf W w hW,actualModeMomentWeightedPf W _ hW,actualModeMomentWeightedPf W _ hW]
  simp_rw [actualModeMomentOne,mul_one,actualModeMomentSquare]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro A _
    exact actualModeDNonneg W hW A
  · intro A _
    exact mul_nonneg (actualModeDNonneg W hW A) (sq_nonneg _)
  · intro A _
    ring_nf
    exact le_rfl

end
end OriginalActualPairedGram432

set_option linter.unusedSectionVars false
namespace XuGap.ActualU2SquareCoefficient
noncomputable section
open scoped BigOperators
open Finset
variable {I:Type*} [Fintype I] [DecidableEq I]
def subsetExponent (A:Finset I):I→₀ℕ:=∑ i∈A,Finsupp.single i 1
theorem subsetExponent_apply (A:Finset I) (i:I):subsetExponent A i=if i∈A then 1 else 0 := by
  simp [subsetExponent,Finsupp.finsetSum_apply,Finsupp.single_apply]
theorem complement_exponent (A B:Finset I):
    subsetExponent A+subsetExponent B=subsetExponent univ ↔ B=univ\A := by
  constructor
  · intro h
    ext i
    have hh:=congrArg (fun z:I→₀ℕ=>z i) h
    change (subsetExponent A+subsetExponent B) i=subsetExponent univ i at hh
    rw [Finsupp.add_apply,subsetExponent_apply,subsetExponent_apply,subsetExponent_apply] at hh
    simp only [Finset.mem_univ,if_true] at hh
    by_cases ha:i∈A <;> by_cases hb:i∈B <;> simp [ha,hb] at *
  · intro h
    subst B
    ext i
    rw [Finsupp.add_apply,subsetExponent_apply,subsetExponent_apply,subsetExponent_apply]
    by_cases ha:i∈A <;> simp [ha]
def pairedPolynomial (P:Finset I→ℂ):MvPolynomial I ℂ :=
  ∑ A:Finset I,MvPolynomial.monomial (subsetExponent A) (P A)
theorem square_full_coefficient (P:Finset I→ℂ):
    MvPolynomial.coeff (subsetExponent (univ:Finset I)) (pairedPolynomial P^2)=
      ∑ A:Finset I,P A*P (univ\A) := by
  rw [pow_two]
  unfold pairedPolynomial
  simp only [Finset.sum_mul,Finset.mul_sum,MvPolynomial.monomial_mul,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.sum_eq_single (univ\A)]
  · have he:subsetExponent A+subsetExponent (univ\A)=subsetExponent univ := (complement_exponent _ _).mpr rfl
    rw [add_comm] at he
    simp [he,mul_comm]
  · intro B _ hB
    have hn:subsetExponent A+subsetExponent B≠subsetExponent univ:=fun h=>hB ((complement_exponent _ _).mp h)
    have hn' : subsetExponent B+subsetExponent A≠subsetExponent univ:=by rw [add_comm]; exact hn
    simp [hn']
  · simp
end
end XuGap.ActualU2SquareCoefficient

namespace XuGap.ActualU2CauchyBinetLabeled
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm Finset
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J]
theorem determinant_rectangular_expand (A:Matrix I J ℂ) (B:Matrix J I ℂ):
    (A*B).det=∑ f:I→J,(A.submatrix id f).det * ∏ i,B (f i) i := by
  classical
  calc
    _ = ∑ f:I→J,∑ σ:Perm I,((sign σ:ℤ):ℂ)*∏ i,A (σ i) (f i)*B (f i) i := by
      simp only [Matrix.det_apply',Matrix.mul_apply,Finset.prod_univ_sum,Finset.mul_sum,Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [Matrix.det_apply',Matrix.submatrix_apply,id_eq,Finset.sum_mul,Finset.prod_mul_distrib]
      apply Finset.sum_congr rfl
      intro σ _
      ring
theorem determinant_cauchy_binet_labeled (A:Matrix I J ℂ) (B:Matrix J I ℂ):
    (∑ f:I→J,(A.submatrix id f).det*(B.submatrix f id).det)=
      ((Fintype.card I).factorial:ℂ)*(A*B).det := by
  classical
  simp only [Matrix.det_apply' (B.submatrix _ _),Matrix.submatrix_apply,id_eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs (σ:Perm I):
      (∑ f:I→J,(A.submatrix id f).det*(((sign σ:ℤ):ℂ)*∏ i,B (f (σ i)) i))=(A*B).det := by
    rw [determinant_rectangular_expand]
    let e:(I→J)≃(I→J):=Equiv.piCongrLeft' (fun _=>J) σ.symm
    apply Fintype.sum_equiv e
    intro f
    have he: ∀ i,e f i=f (σ i) := by intro i; rfl
    have hdet:(A.submatrix id (e f)).det=((sign σ:ℤ):ℂ)*(A.submatrix id f).det := by
      have hA:A.submatrix id (e f)=(A.submatrix id f).submatrix id σ := by ext i j; simp [Matrix.submatrix_apply,he]
      rw [hA,Matrix.det_permute']
    rw [hdet]
    simp only [he]
    ring
  rw [show (∑ σ:Perm I,∑ f:I→J,(A.submatrix id f).det*(((sign σ:ℤ):ℂ)*∏ i,B (f (σ i)) i))=
      ∑ _ : Perm I,(A*B).det from Finset.sum_congr rfl (fun σ _=>hs σ)]
  simp [Fintype.card_perm,nsmul_eq_mul]
end
end XuGap.ActualU2CauchyBinetLabeled

namespace XuGap.ActualU2PositivePolynomialIdentity
noncomputable section
open MvPolynomial
theorem positive_eval_zero {n:ℕ} (P:MvPolynomial (Fin n) ℂ)
    (h:∀ x:Fin n→ℝ,(∀ i,0<x i)→eval (fun i=>(x i:ℂ)) P=0):P=0 := by
  induction n with
  | zero =>
    apply (MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)).injective
    rw [RingEquiv.map_zero]
    obtain ⟨a,rfl⟩:=(MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)).symm.surjective P
    simp only [RingEquiv.apply_symm_apply]
    have hh:=h finZeroElim (fun i=>Fin.elim0 i)
    simpa using hh
  | succ n ih =>
    apply (finSuccEquiv ℂ n).injective
    rw [map_zero]
    letI : Infinite ℂ := Infinite.of_injective Complex.ofReal Complex.ofReal_injective
    letI : Infinite (MvPolynomial (Fin n) ℂ) := Infinite.of_injective MvPolynomial.C (MvPolynomial.C_injective _ _)
    apply Polynomial.funext
    intro q
    rw [Polynomial.eval_zero]
    apply ih
    intro x hx
    let E:=eval (fun i=>(x i:ℂ))
    let R:Polynomial ℂ:=(finSuccEquiv ℂ n P).map E
    have hR:R=0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply ((Set.Ioi_infinite (0:ℝ)).image Complex.ofReal_injective.injOn).mono
      intro z hz
      obtain ⟨a,ha,rfl⟩:=hz
      change R.eval (a:ℂ)=0
      have hh:=eval_polynomial_eval_finSuccEquiv (x:=fun i=>(x i:ℂ)) P (C (a:ℂ))
      have he:eval (Fin.cases (a:ℂ) (fun i=>(x i:ℂ))) P=0 := by
        let y:Fin (n+1)→ℝ:=Fin.cons a x
        have hfun:Fin.cases (a:ℂ) (fun i=>(x i:ℂ))=fun i=>(y i:ℂ) := by
          funext i; refine Fin.cases rfl (fun j=>rfl) i
        rw [hfun]
        exact h y (by intro i; refine Fin.cases ha hx i)
      simp only [eval_C] at hh
      have hz:E (Polynomial.eval (C (a:ℂ)) (finSuccEquiv ℂ n P))=0 := by
        simpa [E] using hh.trans he
      unfold R
      rw [Polynomial.eval_map]
      change Polynomial.eval₂ E (a:ℂ) (finSuccEquiv ℂ n P)=0
      have hq:E (C (a:ℂ))=(a:ℂ):=eval_C _
      rw [←hq,Polynomial.eval₂_at_apply]
      exact hz
    have hh:=congrArg (Polynomial.eval (E q)) hR
    rw [Polynomial.eval_zero] at hh
    change E (Polynomial.eval q (finSuccEquiv ℂ n P))=0
    rw [←Polynomial.eval₂_at_apply E q,Polynomial.eval₂_eq_eval_map]
    exact hh
theorem positive_eval_eq {n:ℕ} (P Q:MvPolynomial (Fin n) ℂ)
    (h:∀ x:Fin n→ℝ,(∀ i,0<x i)→eval (fun i=>(x i:ℂ)) P=eval (fun i=>(x i:ℂ)) Q):
    P=Q := by
  apply sub_eq_zero.mp
  apply positive_eval_zero
  intro x hx
  rw [map_sub,h x hx,sub_self]
end
end XuGap.ActualU2PositivePolynomialIdentity

namespace OriginalActualPairedGram432
open scoped Matrix BigOperators ComplexOrder MatrixOrder
open Matrix Equiv U08Rect MvPolynomial
open XuGap.ActualU2SquareCoefficient XuGap.ActualU2CauchyBinetLabeled XuGap.ActualU2PositivePolynomialIdentity
noncomputable section
def occurrenceExponent {I J:Type*} [Fintype I] [DecidableEq J] (f:I→J):J→₀ℕ:=∑ i,Finsupp.single (f i) 1
theorem occurrenceExponent_apply {I J:Type*} [Fintype I] [DecidableEq J] (f:I→J) (j:J):
    occurrenceExponent f j=(Finset.univ.filter fun i=>f i=j).card := by
  simp [occurrenceExponent,Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.sum_boole]
theorem occurrenceExponent_injective {I J:Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (f:I→J) (hf:Function.Injective f):
    occurrenceExponent f=subsetExponent (Finset.univ.image f) := by
  classical
  ext j
  rw [occurrenceExponent_apply,subsetExponent_apply]
  by_cases h:j∈Finset.univ.image f
  · simp only [h,if_true]
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h
    have he:Finset.univ.filter (fun k=>f k=j)={i} := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro hk
        exact hf (hk.trans hi.symm)
      · intro hk
        subst k
        exact hi
    rw [he,Finset.card_singleton]
  · simp only [h,if_false]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    exact h (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,(Finset.mem_filter.mp hk).2⟩)
theorem eval_occurrence_monomial {I J:Type*} [Fintype I] [DecidableEq J]
    (f:I→J) (t:J→ℂ) (b:ℂ):
    eval t (monomial (occurrenceExponent f) b)=b*∏ i,t (f i) := by
  classical
  rw [eval_monomial]
  unfold occurrenceExponent
  -- Finsupp.prod turns addition into multiplication, then evaluate the single exponent.
  rw [←Finsupp.prod_finsetSum_index (fun a=>pow_zero (t a)) (fun a b c=>pow_add (t a) b c)]
  simp

variable {m r:ℕ}
def pairedOccupation (W:QRows m r):MvPolynomial (Fin m) ℂ:=
  ∑ A∈(actualKeys (ι:=Fin r) (κ:=Fin m)).attach,
    monomial (occurrenceExponent (modeRepresentative A)) (modeCoeff (fun _=>1) (W.map star) A.val)

theorem pairedOccupation_eval (W:QRows m r)(hW:QRect W)(w:Fin m→ℝ):
    eval (fun i=>(w i:ℂ)) (pairedOccupation W)=pairedPf (weightedGram W w*Jstd r):=by
  unfold pairedOccupation
  rw [map_sum, actualWeightedGramModeSum W w hW]
  conv_rhs => rw [←Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro A _
  rw [eval_occurrence_monomial,actualModeRepresentativeCoeff W w A]
  have hh:=actualModeRepresentativeCoeff W (fun _=>1) A
  rw [actualModeMomentOne,Complex.ofReal_one,mul_one] at hh
  rw [hh]
  unfold modeMoment
  push_cast
  rfl

def complexSelected (W:QRows m r) (f:PIndex r→PIndex m):QMat r:=W.submatrix f id

def complexOccupation (W:QRows m r):MvPolynomial (Fin m) ℂ:=
  C (((r*2).factorial:ℂ)⁻¹)*∑ f:PIndex r→PIndex m,
    monomial (occurrenceExponent (fun i=>(f i).1)) (star (complexSelected W f).det*(complexSelected W f).det)

theorem weighted_selected_adjoint (W:QRows m r) (w:Fin m→ℝ) (f:PIndex r→PIndex m):
    (Wᴴ*samePairDiagonal w).submatrix id f=(complexSelected W f)ᴴ*Matrix.diagonal (fun i=>(w (f i).1:ℂ)) := by
  ext i j
  simp [samePairDiagonal,complexSelected,Matrix.mul_diagonal,Matrix.submatrix_apply,Matrix.conjTranspose_apply]

theorem complexOccupation_eval (W:QRows m r) (w:Fin m→ℝ):
    eval (fun i=>(w i:ℂ)) (complexOccupation W)=(weightedGram W w).det := by
  unfold complexOccupation
  rw [map_mul,eval_C,map_sum]
  simp_rw [eval_occurrence_monomial]
  have hh:=determinant_cauchy_binet_labeled (Wᴴ*samePairDiagonal w) W
  have hcard:Fintype.card (PIndex r)=r*2:=by simp [PIndex]
  rw [hcard] at hh
  simp_rw [weighted_selected_adjoint,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_conjTranspose] at hh
  have he:(∑ f:PIndex r→PIndex m,
      star (complexSelected W f).det*(complexSelected W f).det*∏ i,(w (f i).1:ℂ))=
      ((r*2).factorial:ℂ)*(weightedGram W w).det := by
    unfold weightedGram
    rw [←hh]
    apply Finset.sum_congr rfl
    intro f _
    change _=star (complexSelected W f).det*(∏ i,(w (f i).1:ℂ))*(complexSelected W f).det
    ring
  rw [he,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (r*2)),one_mul]

theorem actualOccupationSquare (W:QRows m r)(hW:QRect W):pairedOccupation W^2=complexOccupation W:=by
  apply positive_eval_eq
  intro t ht
  rw [map_pow,pairedOccupation_eval W hW,complexOccupation_eval]
  exact actualHermitianPairedGramSquare _ (actualWeightedGramPSD W t (fun i=>(ht i).le))
    (actualWeightedGramQuaternion W t (fun i=>(ht i).le) hW)

end
end OriginalActualPairedGram432
#print axioms OriginalActualPairedGram432.pairedOccupation_eval
#print axioms OriginalActualPairedGram432.complexOccupation_eval
#print axioms OriginalActualPairedGram432.actualOccupationSquare
