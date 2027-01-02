import PairDifference

/-! Complex conjugation in the doubled Grassmann integral, including at singular kernels. -/
namespace Paper.Occupied
open Matrix
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem qword_real (l : List n) :
    star (berezinOn (word l)) = berezinOn (word l) := by
  have e : word l = ExteriorAlgebra.ιMulti ℂ l.length
      (fun i => (Pi.single (l.get i) 1 : n → ℂ)) := by
    rw [ExteriorAlgebra.ιMulti_apply,word]
    conv_lhs => rw [← List.ofFn_get l,List.map_ofFn]
    rfl
  rw [e,berezinOn,ExteriorAlgebra.liftAlternating_apply_ιMulti]
  split_ifs with h
  · change star ((Pi.basisFun ℂ n).det _) = (Pi.basisFun ℂ n).det _
    rw [Pi.basisFun_det_apply]
    refine ((starRingEnd ℂ).map_det _).trans (congrArg det ?_)
    ext i j
    change star ((Pi.single _ (1:ℂ) : n → ℂ) j) = _
    simp [Pi.single_apply]
  · simp

private theorem qform_conj (M : Matrix n n ℂ) (k : ℕ) (l : List n) :
    star (berezinOn (form M ^ k * word l)) =
      berezinOn (form (M.map star) ^ k * word l) := by
  induction k generalizing l with
  | zero => rw [pow_zero,pow_zero,one_mul,qword_real]
  | succ k ih =>
    have e (A : Matrix n n ℂ) :
        berezinOn (form A ^ (k+1) * word l) =
          (1/2:ℂ) * ∑ i, ∑ j, A i j * berezinOn (form A ^ k * word (i::j::l)) := by
      rw [pow_succ,mul_assoc,show form A * word l =
          (1/2:ℂ) • ∑ i, ∑ j, A i j • word (i::j::l) by
          simp only [form,smul_mul_assoc,Finset.sum_mul,word,List.map_cons,List.prod_cons,
            mul_assoc]]
      simp only [mul_smul_comm,Finset.mul_sum,map_smul,map_sum,smul_eq_mul]
    rw [e,e]
    simp only [star_mul',star_sum,star_div₀,star_one,star_ofNat,ih,Matrix.map_apply]

theorem gaussian_word_conj (M : Matrix n n ℂ) (l : List n) :
    star (berezinOn (gaussianOn M * word l)) =
      berezinOn (gaussianOn (M.map star) * word l) := by
  simp only [gaussianOn,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,
    star_sum,star_mul',star_inv₀,star_natCast,qform_conj]

private theorem qfirst_word (l : List n) :
    subst first (word l) = word (l.map (Sum.inl : n → n ⊕ n)) := by
  have h (i : n) : subst first (gen i) = gen (Sum.inl (β:=n) i) := by
    rw [subst_gen]
    simp [Fintype.sum_sum_type,first,Matrix.one_apply]
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    rw [List.map_cons,show word (i::l) = gen i * word l by simp [word],
      map_mul,h,ih]
    simp [word]

variable {N : ℕ+}

theorem sigmaConstant_real (N : ℕ+) : star (sigmaConstant N) = sigmaConstant N := by
  let C := onSpin (N:=N) chargeConj
  let A := fromBlocks (-C) 0 0 C
  have e : berezinOn (gaussianOn A) = sigmaConstant N := by
    have h := shear_integral (R:=1) (K:=A) (A:=-C) (B:=C)
      (by rw [transpose_one,one_mul,mul_one]) det_one 1
    rw [mul_one,map_one,mul_one,partial_first,mul_smul_comm,mul_one,map_smul,smul_eq_mul] at h
    exact h
  have hc : C.map star = C := by rw [show C = onSpin (N:=N) chargeConj from rfl,spin_conj,charge_conj]
  have ha : A.map star = A := by
    ext i j
    have h (p q : Component N) : star (C p q) = C p q := congrFun (congrFun hc p) q
    rcases i with i|i <;> rcases j with j|j <;> simp only [A,Matrix.map_apply,
      fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      Matrix.neg_apply,Matrix.zero_apply,star_neg,star_zero,h]
  have h := gaussian_word_conj A []
  rw [ha,word,List.map_nil,List.prod_nil,mul_one,e] at h
  exact h

variable (cut : Lattice N) (U : GaugeField N)

private theorem qkernel (hu : Regular U) :
    let J := onSpin (N:=N) realForm
    let R := fromBlocks J 0 0 J
    Rᵀ * (kernel cut U).map star * R = kernel cut U := by
  intro J R
  let C := onSpin (N:=N) chargeConj
  let D := overlap cut U
  have hJ : Jᵀ * J = 1 := by unfold J; rw [spin_transpose,spin_mul,real_unit,spin_one]
  have ht : Jᵀ = -J := by
    have e : realFormᵀ = -realForm := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [realForm]
    unfold J
    rw [spin_transpose,e,spin_neg]
  have hc : C.map star = C := by unfold C; rw [spin_conj,charge_conj]
  have hjc : Jᵀ * C = C * Jᵀ := by
    unfold C J
    rw [spin_transpose,spin_mul,spin_mul,charge_real]
  have hjd : Jᵀ * D.map star = D * Jᵀ := by
    rw [ht,neg_mul,mul_neg]
    exact congrArg Neg.neg (overlap_conj cut U hu)
  have hD : (C * (D-1)).map star = C * (D.map star - 1) := by
    change (starRingEnd ℂ).mapMatrix (C * (D-1)) = _
    rw [map_mul,map_sub,map_one]
    exact congrArg (fun A => A * (D.map star - 1)) hc
  have he : (kernel cut U).map star = fromBlocks (-C) C C (C * (D.map star - 1)) := by
    have hn : (-C).map star = -C := by
      change (starRingEnd ℂ).mapMatrix (-C) = _
      rw [map_neg]
      exact congrArg Neg.neg hc
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · exact congrFun (congrFun hn i) j
    · exact congrFun (congrFun hc i) j
    · exact congrFun (congrFun hc i) j
    · exact congrFun (congrFun hD i) j
  have a : Jᵀ * C * J = C := by rw [hjc,mul_assoc,hJ,mul_one]
  have b : Jᵀ * (C * (D.map star - 1)) * J = C * (D - 1) := by
    rw [← mul_assoc,hjc,mul_assoc C,mul_sub Jᵀ,hjd,mul_one,mul_assoc C,sub_mul,
      mul_assoc,hJ,mul_one]
  unfold R
  rw [he,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [transpose_zero,zero_mul,mul_zero,add_zero,zero_add,mul_neg,neg_mul,neg_zero,a,b]
  rfl

theorem fiber_word_conj (hu : Regular U) (l : List (Component N)) :
    star (fiber cut U (word l) / sigmaConstant N) =
      fiber cut U (subst (onSpin realForm) (word l)) / sigmaConstant N := by
  let J := onSpin (N:=N) realForm
  let R := fromBlocks J 0 0 J
  have hJ : Jᵀ * J = 1 := by unfold J; rw [spin_transpose,spin_mul,real_unit,spin_one]
  have hd : R.det = 1 := by
    have t := congrArg det hJ
    rw [det_mul,det_transpose,det_one] at t
    rw [show R = fromBlocks J 0 0 J from rfl,det_fromBlocks_zero₂₁,t]
  have he := berezin_change (qkernel cut U hu) hd (subst first (word l))
  have hr : subst R (subst first (word l)) = subst first (subst J (word l)) := by
    exact (subst_comp first R (word l)).trans
      ((congrArg (fun S => subst S (word l)) (first_mul J 0 J)).symm.trans
        (subst_comp J first (word l)).symm)
  rw [hr,qfirst_word] at he
  rw [star_div₀,sigmaConstant_real,fiber_apply,fiber_apply,qfirst_word,gaussian_word_conj]
  exact congrArg (· / sigmaConstant N) he.symm

def colourChirality (p : (Lattice N × Bool) × Fin 3) : ℂ :=
  if p.1.2 then 1 else -1

theorem subst_colourLeft (p : (Lattice N × Bool) × Fin 3) :
    subst (onSpin realForm) (gen (colourLeft p)) = colourChirality p • gen (colourRight p) := by
  have h (q : Component N) : onSpin realForm (colourLeft p) q =
      if q = colourRight p then colourChirality p else 0 := by
    obtain ⟨⟨x,u⟩,a⟩ := p
    obtain ⟨y,i,b⟩ := q
    cases u <;> fin_cases i <;>
      simp [colourLeft,colourRight,colourChirality,onSpin,realForm,Matrix.one_apply,eq_comm,ite_and]
  rw [subst_gen]
  simp only [h,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem subst_colourRight (p : (Lattice N × Bool) × Fin 3) :
    subst (onSpin realForm) (gen (colourRight p)) = -colourChirality p • gen (colourLeft p) := by
  have h (q : Component N) : onSpin realForm (colourRight p) q =
      if q = colourLeft p then -colourChirality p else 0 := by
    obtain ⟨⟨x,u⟩,a⟩ := p
    obtain ⟨y,i,b⟩ := q
    cases u <;> fin_cases i <;>
      simp [colourLeft,colourRight,colourChirality,onSpin,realForm,Matrix.one_apply,eq_comm,ite_and]
  rw [subst_gen]
  simp only [h,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem colourChirality_mul (p q : (Lattice N × Bool) × Fin 3) :
    colourChirality p * colourChirality q = if p.1.2 = q.1.2 then 1 else -1 := by
  unfold colourChirality
  cases p.1.2 <;> cases q.1.2 <;> simp

theorem subst_colourPair (p : (Lattice N × Bool) × Fin 3) :
    subst (onSpin realForm) (colourPair p) = colourPair p := by
  change subst _ (gen (colourLeft p) * gen (colourRight p)) = gen (colourLeft p) * gen (colourRight p)
  rw [map_mul,subst_colourLeft,subst_colourRight,smul_mul_smul_comm,mul_neg,
    colourChirality_mul,if_pos rfl,neg_smul,one_smul,gen_swap (colourRight p),neg_neg]

theorem colourPair_prod_word (v : List ((Lattice N × Bool) × Fin 3)) :
    ∃ l, (v.map colourPair).prod = word l := by
  induction v with
  | nil => exact ⟨[],by simp [word]⟩
  | cons p v ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨colourLeft p::colourRight p::l,?_⟩
    rw [List.map_cons,List.prod_cons,hl]
    change gen (colourLeft p) * gen (colourRight p) * word l = _
    simp [word,mul_assoc]

theorem fiber_colour_word_conj (hu : Regular U) (v : List ((Lattice N × Bool) × Fin 3))
    (i j : Component N) :
    star (fiber cut U ((v.map colourPair).prod * (gen i * gen j)) / sigmaConstant N) =
      fiber cut U ((v.map colourPair).prod *
        (subst (onSpin realForm) (gen i) * subst (onSpin realForm) (gen j))) / sigmaConstant N := by
  have hv : subst (onSpin realForm) (v.map colourPair).prod = (v.map colourPair).prod := by
    induction v with
    | nil => simp
    | cons p v ih => rw [List.map_cons,List.prod_cons,map_mul,subst_colourPair,ih]
  obtain ⟨l,hl⟩ := colourPair_prod_word v
  have he := fiber_word_conj cut U hu (l ++ [i,j])
  rw [word_append,← hl,show word [i,j] = gen i * gen j by simp [word],
    map_mul (subst (onSpin realForm)),hv,map_mul (subst (onSpin realForm))] at he
  exact he

/-- Two left components with any common list of spectator pairs. -/
theorem fiber_pair_LL_word (hu : Regular U) (v : List ((Lattice N × Bool) × Fin 3))
    (p q : (Lattice N × Bool) × Fin 3) :
    star (fiber cut U ((v.map colourPair).prod * (gen (colourLeft p) * gen (colourLeft q))) /
      sigmaConstant N) =
    colourChirality p * colourChirality q *
      (fiber cut U ((v.map colourPair).prod * (gen (colourRight p) * gen (colourRight q))) /
        sigmaConstant N) := by
  rw [fiber_colour_word_conj cut U hu,subst_colourLeft,subst_colourLeft,smul_mul_smul_comm,
    mul_smul_comm,map_smul,smul_eq_mul,mul_div_assoc]

/-- The mixed pair has the opposite sign, with identical spectators. -/
theorem fiber_pair_LR_word (hu : Regular U) (v : List ((Lattice N × Bool) × Fin 3))
    (p q : (Lattice N × Bool) × Fin 3) :
    star (fiber cut U ((v.map colourPair).prod * (gen (colourLeft p) * gen (colourRight q))) /
      sigmaConstant N) =
    -(colourChirality p * colourChirality q) *
      (fiber cut U ((v.map colourPair).prod * (gen (colourRight p) * gen (colourLeft q))) /
        sigmaConstant N) := by
  rw [fiber_colour_word_conj cut U hu,subst_colourLeft,subst_colourRight,smul_mul_smul_comm,
    mul_smul_comm,map_smul,smul_eq_mul,mul_div_assoc,mul_neg]

theorem fiber_pair_LL (hu : Regular U) (p q : (Lattice N × Bool) × Fin 3) :
    star (fiber cut U (gen (colourLeft p) * gen (colourLeft q)) / sigmaConstant N) =
    colourChirality p * colourChirality q *
      (fiber cut U (gen (colourRight p) * gen (colourRight q)) / sigmaConstant N) := by
  simpa only [List.map_nil,List.prod_nil,one_mul] using fiber_pair_LL_word cut U hu [] p q

theorem fiber_pair_LR (hu : Regular U) (p q : (Lattice N × Bool) × Fin 3) :
    star (fiber cut U (gen (colourLeft p) * gen (colourRight q)) / sigmaConstant N) =
    -(colourChirality p * colourChirality q) *
      (fiber cut U (gen (colourRight p) * gen (colourLeft q)) / sigmaConstant N) := by
  simpa only [List.map_nil,List.prod_nil,one_mul] using fiber_pair_LR_word cut U hu [] p q

end
end Paper.Occupied
