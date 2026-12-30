import Paper.Partition
import YM.CF.Fock.Reap
import YM.CF.Fock.Switchboard
import YM.CF.Fock.InjectC
import YM.CF.Vale.Honor
import YM.CF.Scree.Locus
import Paper.Index

/-! # The filled state and the Pfaffian

Let `H` be a hermitian invertible matrix and `J` an antisymmetric unitary matrix with `H J = J conj(H)`. The filled state of `H`
is the wedge product of the eigenvectors of `H` with positive eigenvalue. The wedge product has a free phase. We fix it by the
condition that the scalar product with the pair state `exp (½ Σ J_ij a†_i a†_j) |0⟩` is one (`filledState_spec`). This phase
convention depends on `J` only, not on `H`.

* `filled_pfaffian`: for a diagonal chirality `γ` with entries `±1` that commutes with `J`, the scalar product of the filled states
  of `γ` and of `H` is the Pfaffian of `C D` divided by the Pfaffian of `C`, where `C = J* γ` and `D = (1 + γ sign H)/2`.
* `gluino_filled`: the case of the gluino on the lattice. `H` is the hermitian Wilson operator and `D` the overlap operator.
* `gluino_cut`: the gluino integral does not depend on the place where the fermion field changes sign.
* `change_pfaffian`, `library_pfaffian`, `library_berezin`: the vector `changeM`, from which the density of the lattice theory in the
  flow of the coupling is built, is such a filled state. Its component along the fixed vector `mateK`, which `beamZ` reads off, is the
  same Pfaffian. -/
namespace Paper
open Matrix Complex YM.CF YM.CF.Fock
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
attribute [local instance] opCStarAlgebra

section Algebra
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The projection on the eigenvectors of `H` with positive eigenvalue, `(1 + sign H)/2`. -/
def positiveModes (H : Matrix n n ℂ) : Matrix n n ℂ := (1/2:ℝ) • (1 + cfc Real.sign H)

lemma sign_square {H : Matrix n n ℂ} (h : IsSelfAdjoint H) (u : IsUnit H) : cfc Real.sign H * cfc Real.sign H = 1 := by
  rw [← cfc_mul (R:=ℝ) _ _ H (Set.Finite.continuousOn (Matrix.finite_real_spectrum) _)
    (Set.Finite.continuousOn (Matrix.finite_real_spectrum) _)]
  rw [← cfc_one ℝ H]
  refine cfc_congr fun x hx => ?_
  have : x ≠ 0 := fun z => spectrum.zero_notMem ℝ u (z ▸ hx)
  rcases Real.sign_apply_eq_of_ne_zero x this with q | q <;> simp [q]
lemma positive_projection {H : Matrix n n ℂ} (h : IsSelfAdjoint H) (u : IsUnit H) : IsStarProjection (positiveModes H) := by
  have a := sign_square h u
  have b : IsSelfAdjoint (cfc Real.sign H) := cfc_predicate _ _
  constructor
  · unfold IsIdempotentElem positiveModes
    rw [smul_mul_smul_comm,add_mul,mul_add,mul_add,a,one_mul,mul_one,one_mul]; module
  · unfold positiveModes
    exact (IsSelfAdjoint.all _).smul ((IsSelfAdjoint.one _).add b)
lemma positive_symmetry {H J : Matrix n n ℂ} (h : IsSelfAdjoint H) (c : H * J = J * H.map star) :
    positiveModes H * J = J * (positiveModes H).map star := by
  obtain ⟨p,hp⟩ := cfc_is_polynomial H h Real.sign
  have a := intertwine_aeval c p
  have e : (positiveModes H).map star = (1/2:ℝ) • (1 + (cfc Real.sign H).map star) := cc_rsmul (n:=n) _ _ |>.trans (by
    rw [cc_add,cc_one]; rfl)
  rw [e,hp,conj_aeval]
  unfold positiveModes
  rw [hp,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,a,one_mul,mul_one]

/-! ### Determinants of blocks -/
variable (P Q : Matrix n n ℂ)
/-- `P Q + (1-P)(1-Q)`. For the projections of two gradings this is the overlap operator. -/
def mixture : Matrix n n ℂ := P * Q + (1-P) * (1-Q)
variable {P Q}
lemma mixture_carry (p : IsIdempotentElem P) (q : IsIdempotentElem Q) : P * mixture P Q = mixture P Q * Q := by
  unfold mixture
  have p : P*P=P := p
  have q : Q*Q=Q := q
  have a : P*(1-P)=0 := by rw [mul_sub,p,mul_one,sub_self]
  have b : (1-Q)*Q=0 := by rw [sub_mul,q,one_mul,sub_self]
  rw [mul_add,add_mul,← mul_assoc,← mul_assoc,p,a,zero_mul,add_zero,mul_assoc P,q,mul_assoc (1-P),b,mul_zero,add_zero]
lemma mixture_zero (p : IsIdempotentElem P) (q : IsIdempotentElem Q) (h : trace P ≠ trace Q) : det (mixture P Q) = 0 := by
  by_contra k
  have u : IsUnit (det (mixture P Q)) := isUnit_iff_ne_zero.mpr k
  apply h
  have := congrArg (fun X => trace (X * (mixture P Q)⁻¹)) (mixture_carry p q)
  rwa [mul_assoc,Matrix.mul_nonsing_inv _ u,mul_one,Matrix.trace_mul_comm,← mul_assoc,Matrix.nonsing_inv_mul _ u,one_mul] at this
/-- The minors of a unitary matrix on complementary blocks have the same absolute value. -/
lemma block_dual (p : IsStarProjection P) {W : Matrix n n ℂ} (w : star W * W = 1) :
    det ((1-P)*W*(1-P)+P) = det W * star (det (P*W*P+(1-P))) := by
  have pp : P*P=P := p.isIdempotentElem
  have ps : star P=P := p.isSelfAdjoint
  have q2 : (1-P)*(1-P)=1-P := p.one_sub.isIdempotentElem
  have a : det ((1-P)*W*(1-P)+P) = det (W*(1-P)+P) := by
    have e1 : (1-P)*W*(1-P)+P = 1+(1-P)*((W-1)*(1-P)) := by
      rw [sub_mul W,one_mul,mul_sub (1-P) (W*(1-P)),q2,← mul_assoc]; abel
    have e2 : W*(1-P)+P = 1+(W-1)*(1-P) := by rw [sub_mul W,one_mul]; abel
    rw [e1,e2,Matrix.det_one_add_mul_comm (1-P),mul_assoc,q2]
  have b : star W*(W*(1-P)+P) = (1-P)+star W*P := by rw [mul_add,← mul_assoc,w,one_mul]
  have c : det ((1-P)+star W*P) = star (det (P*W*P+(1-P))) := by
    have e1 : (1-P)+star W*P = 1+(star W-1)*P := by rw [sub_mul,one_mul]; abel
    have e2 : star (P*W*P+(1-P)) = 1+P*((star W-1)*P) := by
      rw [star_add,star_mul,star_mul,star_sub,star_one,ps,sub_mul,mul_sub,one_mul,pp]; abel
    have e3 : star (det (P*W*P+(1-P))) = det (star (P*W*P+(1-P))) := (Matrix.det_conjTranspose _).symm
    rw [e3,e1,e2,Matrix.det_one_add_mul_comm P,mul_assoc,pp]
  have d : det W * det (star W) = 1 := by
    rw [mul_comm,← det_mul,w,det_one]
  rw [a,← c,← b,det_mul,← mul_assoc,d,one_mul]
lemma mixture_split (p : IsStarProjection P) {W : Matrix n n ℂ} (w : star W * W = 1) (w' : W * star W = 1) (q : Q = W * P * star W) :
    ‖det (mixture P Q)‖ = ‖det (P*Q*P+(1-P))‖ := by
  have pp : P*P=P := p.isIdempotentElem
  have ps : star P=P := p.isSelfAdjoint
  have q2 : (1-P)*(1-P)=1-P := p.one_sub.isIdempotentElem
  have o : P*(1-P)=0 := by rw [mul_sub,pp,mul_one,sub_self]
  have o' : (1-P)*P=0 := by rw [sub_mul,pp,one_mul,sub_self]
  have q' : 1-Q = W*(1-P)*star W := by rw [mul_sub,sub_mul,mul_one,w',q]
  have a : mixture P Q * W = P*W*P+(1-P)*W*(1-P) := by
    unfold mixture; rw [q',q,add_mul]; simp only [mul_assoc,w,mul_one]
  have b : P*W*P+(1-P)*W*(1-P) = (P*W*P+(1-P))*((1-P)*W*(1-P)+P) := by
    rw [mul_add,add_mul,add_mul]
    simp only [mul_assoc]
    rw [← mul_assoc P (1-P),o,pp,← mul_assoc (1-P) (1-P),q2,o']; simp only [zero_mul,mul_zero,zero_add,add_zero]
    abel
  have c : P*Q*P+(1-P) = (P*W*P+(1-P))*star (P*W*P+(1-P)) := by
    rw [star_add,star_mul,star_mul,star_sub,star_one,ps,q,mul_add,add_mul,add_mul]
    simp only [mul_assoc]
    rw [← mul_assoc P P,pp,o,← mul_assoc (1-P) P,o',q2]; simp only [zero_mul,mul_zero,zero_add,add_zero]
  have d : ‖det W‖ = 1 := by
    have : det W * star (det W) = 1 := by
      rw [show star (det W) = det (star W) from (Matrix.det_conjTranspose _).symm,← det_mul,w',det_one]
    have t := congrArg norm this
    rw [norm_mul,norm_star,norm_one] at t
    nlinarith [norm_nonneg (det W)]
  have e := congrArg norm (congrArg det a)
  rw [det_mul,norm_mul,d,mul_one,b,det_mul,block_dual p w,norm_mul,norm_mul,d,one_mul,norm_star] at e
  rw [e,c,det_mul,norm_mul]
  congr 1
  rw [show det (star (P*W*P+(1-P))) = star (det (P*W*P+(1-P))) from Matrix.det_conjTranspose _,norm_star]
lemma square_unique {a b : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^2=b^2) : a=b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact h
  have : b=0 := le_antisymm (by rw [h] at ha; exact neg_nonneg.mp ha) hb
  rw [h,this,neg_zero]
lemma positive_det {A : Matrix n n ℂ} (h : 0 ≤ A) : 0 ≤ det A := (Matrix.nonneg_iff_posSemidef.mp h).det_nonneg
end Algebra

section Fock
variable {n : Type*} [LinearOrder n] [Fintype n] {P J : Matrix n n ℂ}

/-- The filled state of `H`: the projection of the pair state `exp (½ Σ J_ij a†_i a†_j) |0⟩` on the line that is spanned by the
wedge product of all eigenvectors of `H` with positive eigenvalue. See `filledState_spec`. -/
def filledState (J H : Matrix n n ℂ) : Wave n := filled (positiveModes H) J

lemma congr_star (V : UNI n) (J : Matrix n n ℂ) : congrC V (congrC (star V) J) = J := by
  have a : V.val*star V.val=1 := V.property.2
  have b : (star V.val)ᵀ*(V.val)ᵀ=1 := by rw [← transpose_mul,a,transpose_one]
  change V.val*(star V.val*J*(star V.val)ᵀ)*(V.val)ᵀ=J
  calc _ = (V.val*star V.val)*J*((star V.val)ᵀ*(V.val)ᵀ) := by simp only [mul_assoc]
    _ = J := by rw [a,b,one_mul,mul_one]
lemma congr_unitary (V : UNI n) (u : J ∈ unitary (Matrix n n ℂ)) : congrC V J ∈ unitary (Matrix n n ℂ) := by
  rw [congr_form]
  exact (unitary _).mul_mem ((unitary _).mul_mem V.property u) (star (ccU V)).property
/-- In a basis of eigenvectors the filled state is a wedge product times the Pfaffian minor of `J`. -/
lemma filled_basis (V : UNI n) (t : Finset n) (J : Matrix n n ℂ) :
    filled (twist V (cutM t)) J = pf (congrC (star V) J) t • wedge V.val t := by
  conv_lhs => rw [← congr_star V J]
  rw [filled_twist,filled,cutLine,cut_oneAct,map_smul]
  change _ • acts (quant V.val) _ = _
  rw [quant_column]; rfl
lemma basis_commute (V : UNI n) (t : Finset n) (c : twist V (cutM t) * J = J * cc (twist V (cutM t))) :
    Commute (cutM t) (congrC (star V) J) := by
  have a : star V.val*V.val=1 := V.property.1
  have a' : (V.val)ᵀ*(star V.val)ᵀ=1 := by rw [← transpose_mul,a,transpose_one]
  have e : cc (twist V (cutM t)) = (star V.val)ᵀ*cutM t*(V.val)ᵀ := by
    rw [cc_twist,twist_formula,cut_real]
    have : star (ccU V).val = (V.val)ᵀ := by ext i j; simp [ccU]
    rw [this]; rfl
  have l : star V.val*(twist V (cutM t)*J)*(star V.val)ᵀ = cutM t*congrC (star V) J := by
    rw [twist_formula]
    calc _ = (star V.val*V.val)*cutM t*(star V.val*J*(star V.val)ᵀ) := by simp only [mul_assoc]
      _ = _ := by rw [a,one_mul]; rfl
  have r : star V.val*(J*cc (twist V (cutM t)))*(star V.val)ᵀ = congrC (star V) J*cutM t := by
    rw [e]
    calc _ = (star V.val*J*(star V.val)ᵀ)*cutM t*((V.val)ᵀ*(star V.val)ᵀ) := by simp only [mul_assoc]
      _ = _ := by rw [a',mul_one]; rfl
  exact l.symm.trans ((congrArg (fun X => star V.val*X*(star V.val)ᵀ) c).trans r)
lemma filled_norm (p : IsStarProjection P) (k : Jᵀ=-J) (u : J ∈ unitary (Matrix n n ℂ)) (c : P*J=J*cc P) : ‖filled P J‖=1 := by
  obtain ⟨V,t,rfl⟩ := spot_projection P p
  have s := pf_unit t ⟨congrC (star V) J,congr_unitary (star V) u⟩ (skew_form (A:=(star V).val) k) (basis_commute V t c)
  rw [filled_basis,norm_smul,wedge_norm,mul_one]; exact s
lemma filled_line (p : IsStarProjection P) (J : Matrix n n ℂ) : acts (lineOp P) (filled P J) = filled P J := by
  unfold filled; rw [← act_mul,show lineOp P*lineOp P=lineOp P from (line_proj p).isIdempotentElem]
lemma filled_phase (p : IsStarProjection P) (k : Jᵀ=-J) (u : J ∈ unitary (Matrix n n ℂ)) (c : P*J=J*cc P) :
    inner ℂ (filled P J) (pairWave J) = (1:ℂ) := by
  have s : star (lineOp P)=lineOp P := (line_proj p).isSelfAdjoint
  have e : inner ℂ (filled P J) (pairWave J) = inner ℂ (filled P J) (filled P J) := by
    conv_lhs => rw [← filled_line p J,← s,act_inner]
    rfl
  rw [e,inner_self_eq_norm_sq_to_K,filled_norm p k u c]; simp

lemma line_entry (P : Matrix n n ℂ) (p : IsStarProjection P) (x : Wave n) (s : Finset n) :
    (acts (lineOp P) x).ofLp s = if trace P = s.card then (acts (quant P) x).ofLp s else 0 := by
  obtain ⟨V,t,rfl⟩ := spot_projection P p
  have r : trace (twist V (cutM t)) = (t.card:ℂ) := by rw [trace_twist,trace_cut]
  have l : lineOp (twist V (cutM t)) = selector n t.card*quant (twist V (cutM t)) := by
    rw [← selector_quant,lineOp,r]
    congr 1
    simp_rw [choose_nat _ _ _ (Finset.card_le_univ t),ite_smul,one_smul,zero_smul]
    rw [Finset.sum_ite_eq,if_pos (Finset.mem_range.mpr (Nat.lt_add_one_of_le (Finset.card_le_univ _)))]
  rw [l,act_mul,selector,cut_apply,r]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Nat.cast_inj]
  congr 1; exact propext eq_comm

/-- The scalar product of two filled states is nonnegative, and its square is a determinant. -/
lemma overlap_square (s : Finset n) (p : IsStarProjection P) (k : Jᵀ=-J) (u : J ∈ unitary (Matrix n n ℂ)) (c : P*J=J*cc P)
    (d : cutM s*J=J*cc (cutM s)) : 0 ≤ inner ℂ (filled (cutM s) J) (filled P J) ∧
      (inner ℂ (filled (cutM s) J) (filled P J))^2 = if trace P = s.card then det (cutM s*P*cutM s+(1-cutM s)) else 0 := by
  set S := cutM s with hS
  have sp : IsStarProjection S := cutM_idp s
  have ss : S*S=S := sp.isIdempotentElem
  have so : S*(1-S)=0 := by rw [mul_sub,ss,mul_one,sub_self]
  have so' : (1-S)*S=0 := by rw [sub_mul,ss,one_mul,sub_self]
  have pu : ‖pf J s‖=1 := pf_unit s ⟨J,u⟩ k (by rw [hS,cut_real] at d; exact d)
  have l : inner ℂ (filled S J) (filled P J) = star (pf J s)*(filled P J).ofLp s := by
    have e : filled S J = pf J s • basisKet s := by rw [filled,cutLine,cut_oneAct]; rfl
    rw [e,inner_smul_left,basis_inner]; rfl
  rw [l,filled,line_entry P p]
  by_cases t : trace P = s.card
  swap
  · rw [if_neg t,if_neg t]; simp
  rw [if_pos t,if_pos t,pair_cov]
  -- the positive operator `A` and its square root
  let A := S*P*S+(1-S)
  have pos : 0 ≤ A := by
    have a : 0 ≤ S*P*S := by
      have := star_left_conjugate_nonneg p.nonneg S
      rwa [sp.isSelfAdjoint.star_eq] at this
    exact add_nonneg a sp.one_sub.nonneg
  have sa : IsSelfAdjoint A := .of_nonneg pos
  obtain ⟨r,hr⟩ := cfc_is_polynomial A sa Real.sqrt
  let B := cfc Real.sqrt A
  have Bp : 0 ≤ B := cfc_nonneg fun x _ => Real.sqrt_nonneg x
  have BB : B*B=A := by
    change cfc Real.sqrt A*cfc Real.sqrt A=A
    rw [← cfc_mul (R:=ℝ) _ _ A]
    conv_rhs => rw [← cfc_id ℝ A]
    exact cfc_congr fun x hx => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg pos hx)
  have AS : A*S=S*A := by
    change (S*P*S+(1-S))*S=S*(S*P*S+(1-S))
    rw [add_mul,mul_add,so,so',mul_assoc _ S S,ss,← mul_assoc S,← mul_assoc S,ss]
  have BS : B*S=S*B := by change cfc _ _*_=_*cfc _ _; rw [hr]; exact intertwine_aeval AS r
  have AJ : A*J=J*Aᵀ := by
    have t1 : ∀ X : Matrix n n ℂ, IsSelfAdjoint X → cc X=Xᵀ := fun X h => by rw [cc,h.star_eq]
    rw [t1 S sp.isSelfAdjoint] at d; rw [t1 P p.isSelfAdjoint] at c
    change (S*P*S+(1-S))*J=J*(S*P*S+(1-S))ᵀ
    rw [transpose_add,transpose_mul,transpose_mul,transpose_sub,transpose_one,add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,d]
    congr 1
    calc _ = S*(P*(S*J)) := by simp only [mul_assoc]
      _ = _ := by rw [d,← mul_assoc P,c,← mul_assoc S,← mul_assoc S,d]; simp only [mul_assoc]
  have BJ : B*J=J*Bᵀ := by
    change cfc _ _*_=_*(cfc _ _)ᵀ; rw [hr,transpose_aeval]; exact intertwine_aeval AJ r
  have e : pf (P*J*Pᵀ) s = quant B s s*pf J s := by
    have q1 : ∀ X : Matrix n n ℂ, pf (S*X*Sᵀ) s = pf X s := fun X => by
      rw [pf_frame (S:=S) rfl X,quantCut]
      simp [cutM]
    have PJ : P*J*Pᵀ=P*J := by
      rw [c,mul_assoc,cc,p.isSelfAdjoint.star_eq,← transpose_mul,p.isIdempotentElem]
    rw [PJ,← q1 (P*J),← pf_frame BS J,← q1 (B*J*Bᵀ),mul_assoc B,← BJ,← mul_assoc B,BB]
    congr 1
    change _=S*((S*P*S+(1-S))*J)*Sᵀ
    have dT : J*Sᵀ=S*J := by rw [d,cc,sp.isSelfAdjoint.star_eq]
    calc S*(P*J)*Sᵀ = S*P*(J*Sᵀ) := by simp only [mul_assoc]
      _ = (S*P*S)*J := by rw [dT]; simp only [mul_assoc]
      _ = (S*(S*P*S+(1-S))*S)*J := by
        congr 1; rw [mul_add,so,add_zero]; simp only [mul_assoc]; rw [ss,← mul_assoc S S,ss]
      _ = _ := by simp only [mul_assoc,dT]
  have QB : quant B s s = det (S*B*S+(1-S)) := principal B s
  have Q0 : 0 ≤ quant B s s := by
    rw [QB]; refine positive_det (add_nonneg ?_ sp.one_sub.nonneg)
    have := star_left_conjugate_nonneg Bp S
    rwa [sp.isSelfAdjoint.star_eq] at this
  have Q2 : quant B s s*quant B s s = det (S*P*S+(1-S)) := by
    rw [← column_product BS B,BB,principal]
    congr 1
    change S*(S*P*S+(1-S))*S+(1-S)=_
    rw [mul_add,so,add_zero]; congr 1; simp only [mul_assoc]; rw [ss,← mul_assoc S S,ss]
  change 0 ≤ star (pf J s)*pf (P*J*Pᵀ) s ∧ (star (pf J s)*pf (P*J*Pᵀ) s)^2=_
  have v : star (pf J s)*pf (P*J*Pᵀ) s = quant B s s := by
    rw [e,mul_left_comm,scale_unit_self pu,mul_one]
  rw [v]; exact ⟨Q0,by rw [sq,Q2]⟩

/-- A permutation that carries one set of basis vectors to another one with as many elements. -/
lemma carry_modes {s t : Finset n} (h : t.card = s.card) : ∃ R : Matrix n n ℂ, star R*R=1 ∧ R*star R=1 ∧ R*cutM s*star R=cutM t := by
  obtain ⟨σ,hσ⟩ : ∃ σ : Equiv.Perm n, ∀ i, σ i ∈ s ↔ i ∈ t := by
    let f : {i // i ∈ t} ≃ {i // i ∈ s} := Finset.equivOfCardEq h
    exact ⟨f.extendSubtype,fun i => ⟨fun k => by
      by_contra z; exact f.extendSubtype_not_mem i z k,fun k => f.extendSubtype_mem i k⟩⟩
  let R : Matrix n n ℂ := (1 : Matrix n n ℂ).submatrix σ id
  have sR : star R = (1 : Matrix n n ℂ).submatrix id σ := by
    ext i j; simp [R,Matrix.star_apply,Matrix.one_apply,eq_comm]
  have b : R*star R=1 := by
    rw [sR]; ext i j; simp [R,Matrix.mul_apply,Matrix.one_apply]
  refine ⟨R,mul_eq_one_comm.mp b,b,?_⟩
  rw [sR]
  ext i j
  simp only [R,cutM,Matrix.mul_apply,Matrix.submatrix_apply,id,Matrix.one_apply,Matrix.diagonal_apply]
  by_cases k : i = j
  · subst k; by_cases m : i ∈ t <;> simp [m,hσ]
  · simp [k]
/-- The scalar product of the filled states of two projections is nonnegative, and its square is the determinant of the
overlap operator. -/
lemma overlap_determinant (s : Finset n) (p : IsStarProjection P) (k : Jᵀ=-J) (u : J ∈ unitary (Matrix n n ℂ)) (c : P*J=J*cc P)
    (d : cutM s*J=J*cc (cutM s)) : 0 ≤ inner ℂ (filled (cutM s) J) (filled P J) ∧
      (inner ℂ (filled (cutM s) J) (filled P J))^2 = ‖det (mixture (cutM s) P)‖ := by
  obtain ⟨a,b⟩ := overlap_square s p k u c d
  refine ⟨a,?_⟩
  rw [b]
  by_cases t : trace P = s.card
  swap
  · rw [if_neg t,mixture_zero (cutM_idp s).isIdempotentElem p.isIdempotentElem (by rw [trace_cut]; exact Ne.symm t)]; simp
  rw [if_pos t] at b ⊢
  obtain ⟨V,r,hr⟩ := spot_projection P p
  have q : r.card = s.card := by
    rw [hr,trace_twist,trace_cut] at t; exact_mod_cast t
  obtain ⟨R,r1,r2,r3⟩ := carry_modes q
  have v1 : star V.val*V.val=1 := V.property.1
  have v2 : V.val*star V.val=1 := V.property.2
  rw [mixture_split (cutM_idp s) (W:=V.val*R) (by
    rw [star_mul,mul_assoc,← mul_assoc _ V.val,v1,one_mul,r1]) (by
    rw [star_mul,mul_assoc,← mul_assoc R,r2,one_mul,v2]) (by
    rw [hr,twist_formula,← r3,star_mul]; simp only [mul_assoc])]
  have z : 0 ≤ det (cutM s*P*cutM s+(1-cutM s)) := b ▸ pow_nonneg a 2
  exact (Complex.norm_of_nonneg' z).symm
end Fock

section Pfaffian
variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] (e : ι × Bool ≃ n) {C J V : Matrix n n ℂ}
lemma pairing_transpose : (pairing e)ᵀ=-pairing e := by
  ext p q
  obtain ⟨x,rfl⟩ := e.surjective p; obtain ⟨y,rfl⟩ := e.surjective q
  rw [transpose_apply,neg_apply,pairing_apply,pairing_apply]
  obtain ⟨x,a⟩ := x; obtain ⟨y,b⟩ := y
  by_cases h : x=y
  · subst h; cases a <;> cases b <;> simp
  · simp [h,Ne.symm h]
lemma pairing_square : pairing e*pairing e=-1 := by
  ext p q
  obtain ⟨x,rfl⟩ := e.surjective p; obtain ⟨y,rfl⟩ := e.surjective q
  rw [mul_apply,← e.sum_comp,neg_apply,one_apply]
  simp only [pairing_apply,Fintype.sum_prod_type,Fintype.sum_bool,EmbeddingLike.apply_eq_iff_eq]
  obtain ⟨x,a⟩ := x; obtain ⟨y,b⟩ := y
  rw [Finset.sum_eq_single x]
  · by_cases h : x=y
    · subst h; cases a <;> cases b <;> simp
    · simp [h]
  · intro z _ hz; simp [Ne.symm hz]
  · simp
/-- The Pfaffian of an antisymmetric unitary matrix is not zero. -/
lemma pfaffian_ne (k : Cᵀ=-C) (u : C ∈ unitary (Matrix n n ℂ)) : pfaffian e C ≠ 0 := by
  let K := pairing e
  have kt : Kᵀ=-K := pairing_transpose e
  have kk : K*K=-1 := pairing_square e
  have ks : star K=-K := by
    have r : K.map star=K := by
      ext p q; simp only [K,pairing,map_apply,of_apply]; split_ifs <;> simp
    rw [← kt]; ext p q; exact congrFun (congrFun r q) p
  let D := -(K*C)
  have a : K*D=C := by change K*(-(K*C))=C; rw [mul_neg,← mul_assoc,kk,neg_one_mul,neg_neg]
  have b : Dᵀ*K=K*D := by
    rw [a]; change (-(K*C))ᵀ*K=C
    rw [transpose_neg,transpose_mul,k,kt,neg_mul_neg,neg_mul,mul_assoc,kk,mul_neg,mul_one,neg_neg]
  have ku : K ∈ unitary (Matrix n n ℂ) := by constructor <;> rw [ks] <;> simp [kk]
  have du : D ∈ unitary (Matrix n n ℂ) := by
    have := (unitary (Matrix n n ℂ)).mul_mem ku u
    constructor
    · change star (-(K*C))*(-(K*C))=1; rw [star_neg,neg_mul_neg]; exact this.1
    · change (-(K*C))*star (-(K*C))=1; rw [star_neg,neg_mul_neg]; exact this.2
  have q := pfaffian_sq e K D ⟨du.1.trans du.2.symm⟩ b
  rw [a] at q
  intro z
  rw [z,zero_pow two_ne_zero] at q
  have dd : det D ≠ 0 := by
    intro y; have := congrArg det du.1; rw [det_mul,y,mul_zero,det_one] at this; exact zero_ne_one this
  exact mul_ne_zero dd (pow_ne_zero 2 (pfaffian_pairing e)) q.symm
/-- `(1+V)/2` with a mass term. -/
def interpolation (V : Matrix n n ℂ) (m : ℝ) : Matrix n n ℂ := ((1+m)/2) • 1+((1-m)/2) • V
lemma interpolation_det (a : star V*V=1) {m : ℝ} (hm : 0 < m) : det (interpolation V m)≠0 := by
  intro z
  obtain ⟨v,h0,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  rw [interpolation,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at hv
  have iso : star (V *ᵥ v) ⬝ᵥ (V *ᵥ v)=star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,← Matrix.star_eq_conjTranspose,a,Matrix.vecMul_one]
  have e : ((1+m)/2) • v=-(((1-m)/2) • (V *ᵥ v)) := eq_neg_of_add_eq_zero_left hv
  have f := congrArg (fun x : n → ℂ => star x ⬝ᵥ x) e
  simp only [star_neg,star_smul,star_trivial,neg_dotProduct,dotProduct_neg,smul_dotProduct,dotProduct_smul,iso,smul_smul] at f
  have p : star v ⬝ᵥ v≠0 := fun q => h0 (dotProduct_star_self_eq_zero.mp q)
  have f : (((1+m)/2*((1+m)/2)-(1-m)/2*((1-m)/2)) : ℝ) • (star v ⬝ᵥ v)=0 := by
    rw [sub_smul,f,smul_neg,neg_neg,smul_smul,sub_self]
  have g := (smul_eq_zero.mp f).resolve_right p
  nlinarith
/-- The square and the sign of the Pfaffian of `C (1+V)/2`. -/
lemma pfaffian_ratio (k : Cᵀ=-C) (cu : C ∈ unitary (Matrix n n ℂ)) (vu : V ∈ unitary (Matrix n n ℂ)) (t : Vᵀ*C=C*V)
    (r : (C*V).map star=Jᵀ*(C*V)*J) (r' : C.map star=Jᵀ*C*J) :
    0 ≤ pfaffian e (C*interpolation V 0)/pfaffian e C ∧
      (pfaffian e (C*interpolation V 0)/pfaffian e C)^2=det (interpolation V 0) := by
  have ne := pfaffian_ne e k cu
  let f : ℝ → ℂ := fun m => pfaffian e (C*interpolation V m)/pfaffian e C
  have one : interpolation V 1=1 := by unfold interpolation; norm_num
  have square : ∀ m, f m^2=det (interpolation V m) := fun m => by
    have a := vu.1; have b := vu.2
    have q := pfaffian_sq e C (interpolation V m) (by
      constructor
      change star _*_=_*star _
      unfold interpolation
      simp only [star_add,star_smul,star_one,star_trivial,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,a,b]
      module) (by
      unfold interpolation
      rw [transpose_add,transpose_smul,transpose_smul,transpose_one,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
        mul_smul_comm,t,one_mul,mul_one])
    change (pfaffian e _/pfaffian e C)^2=_
    rw [div_pow,q]; exact mul_div_cancel_right₀ _ (pow_ne_zero 2 ne)
  have real : ∀ m, star (f m)=f m := fun m => by
    have g : ∀ m, star (pfaffian e (C*interpolation V m))=det J*pfaffian e (C*interpolation V m) := fun m => by
      have w : (C*interpolation V m).map star=Jᵀ*(C*interpolation V m)*J := by
        have h : ∀ A : Matrix n n ℂ, A.map star=cc A := fun _ => rfl
        unfold interpolation
        rw [mul_add,mul_smul_comm,mul_smul_comm,mul_one]
        rw [h,cc_add,cc_rsmul,cc_rsmul,← h,← h,r,r',mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc]
      rw [← pfaffian_conj,w,pfaffian_congr]
    have g1 := g 1
    rw [one,mul_one] at g1
    have d : det J≠0 := by
      intro z; rw [z,zero_mul] at g1; exact ne (star_eq_zero.mp g1)
    change star (pfaffian e _/pfaffian e C)=pfaffian e _/pfaffian e C
    rw [star_div₀,g,g1]; exact mul_div_mul_left _ _ d
  have im : ∀ m, (f m).im=0 := fun m => Complex.conj_eq_iff_im.mp (real m)
  have cont : Continuous f := by
    refine ((pfaffian_continuous e).comp (continuous_const.mul ?_)).div_const _
    unfold interpolation
    exact (((continuous_const.add continuous_id).div_const 2).smul continuous_const).add
      (((continuous_const.sub continuous_id).div_const 2).smul continuous_const)
  have nz : ∀ m : ℝ, 0 < m → (f m).re≠0 := fun m hm z => interpolation_det vu.1 hm (by
    rw [← square,show f m=0 from Complex.ext z (im m)]; simp)
  have pos : ∀ m : ℝ, 0 < m → m ≤ 1 → 0<(f m).re := fun m h0 h1 => by
    by_contra hn
    obtain ⟨x,hx,z⟩ := intermediate_value_Icc h1 (Complex.continuous_re.comp cont).continuousOn
      ⟨not_lt.mp hn,by simp only [Function.comp_apply,f]; rw [one,mul_one,div_self ne]; exact zero_le_one⟩
    exact nz x (h0.trans_le hx.1) z
  refine ⟨?_,square 0⟩
  rw [Complex.le_def]
  refine ⟨?_,(im 0).symm⟩
  refine ge_of_tendsto ((Complex.continuous_re.comp cont).continuousWithinAt (s:=Set.Ioi 0) (x:=0)) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α:=ℝ))] with x hx
  exact (pos x hx.1 hx.2).le
end Pfaffian

section Main
variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder n] [Fintype n]
/-- The diagonal matrix with entries `1` on `s` and `-1` elsewhere. -/
def chirality (s : Finset n) : Matrix n n ℂ := diagonal fun i => if i ∈ s then 1 else -1
omit [Fintype n] in
lemma chirality_cut (s : Finset n) : chirality s=(2:ℝ) • cutM s-1 := by
  ext i j; by_cases h : i=j
  · subst h; by_cases m : i ∈ s <;> simp [chirality,cutM,m]; norm_num
  · simp [chirality,cutM,h]
lemma chirality_square (s : Finset n) : chirality s*chirality s=1 := by
  ext i j; by_cases h : i=j
  · subst h; by_cases m : i ∈ s <;> simp [chirality,m]
  · simp [chirality,h]
omit [Fintype n] in
lemma chirality_star (s : Finset n) : star (chirality s)=chirality s := by
  ext i j; by_cases h : i=j
  · subst h; by_cases m : i ∈ s <;> simp [chirality,m]
  · simp [chirality,h,Ne.symm h]
omit [Fintype n] in
lemma chirality_transpose (s : Finset n) : (chirality s)ᵀ=chirality s := by simp [chirality]
omit [Fintype n] in
lemma chirality_real (s : Finset n) : (chirality s).map star=chirality s := by
  rw [show (chirality s).map star=(star (chirality s))ᵀ from rfl,chirality_star,chirality_transpose]
lemma chirality_modes (s : Finset n) : positiveModes (chirality s)=cutM s := by
  have a : IsSelfAdjoint (chirality s) := chirality_star s
  have e : cfc Real.sign (chirality s)=chirality s := by
    conv_rhs => rw [← cfc_id ℝ (chirality s)]
    refine cfc_congr fun x hx => ?_
    have h := spectrum.pow_mem_pow (chirality s) 2 hx
    rw [sq (chirality s),chirality_square] at h
    haveI : Nontrivial (Matrix n n ℂ) := by
      by_contra t; rw [not_nontrivial_iff_subsingleton] at t; simp [spectrum.of_subsingleton] at hx
    rw [spectrum.one_eq,Set.mem_singleton_iff] at h
    have h : (x-1)*(x+1)=0 := by linear_combination h
    rcases mul_eq_zero.mp h with h | h
    · rw [sub_eq_zero.mp h]; simp
    · rw [eq_neg_of_add_eq_zero_left h]; simp [Real.sign_of_neg]
  unfold positiveModes
  rw [e,chirality_cut]; module
/-- **The filled state and the Pfaffian.** Let `H` be hermitian and invertible, `J` antisymmetric and unitary with
`H J = J conj(H)`, and `γ = chirality s` a diagonal chirality that commutes with `J`. The scalar product of the filled state of `γ`,
which does not depend on `H`, with the filled state of `H` is the Pfaffian of `C D` divided by the Pfaffian of `C`, where `C = J* γ`
and `D = (1 + γ sign H)/2`. There is no further constant and no free phase. -/
theorem filled_pfaffian (e : ι × Bool ≃ n) (s : Finset n) {H J : Matrix n n ℂ} (hH : H.IsHermitian) (h0 : IsUnit H)
    (k : Jᵀ=-J) (u : J ∈ unitary (Matrix n n ℂ)) (c : H*J=J*H.map star) (g : chirality s*J=J*chirality s) :
    inner ℂ (filledState J (chirality s)) (filledState J H)=
      pfaffian e (star J*chirality s*((1/2:ℝ) • (1+chirality s*cfc Real.sign H)))/pfaffian e (star J*chirality s) := by
  have sa : IsSelfAdjoint H := hH
  set G := chirality s with hG
  set K := cfc Real.sign H with hK
  have GG : G*G=1 := chirality_square s
  have Gs : star G=G := chirality_star s
  have Gt : Gᵀ=G := chirality_transpose s
  have KK : K*K=1 := sign_square sa h0
  have Ks : star K=K := (cfc_predicate (R:=ℝ) Real.sign H : IsSelfAdjoint _)
  have KJ : K*J=J*Kᵀ := by
    obtain ⟨p,hp⟩ := cfc_is_polynomial H sa Real.sign
    have a := intertwine_aeval c p
    rw [← conj_aeval,← hp] at a
    have : K.map star=Kᵀ := by rw [show K.map star=(star K)ᵀ from rfl,Ks]
    rw [← this]; exact a
  have JJ : star J*J=1 := u.1
  have JJ' : J*star J=1 := u.2
  have Jc : (star J)ᵀ=-star J := by
    have := congrArg star k
    rw [star_neg] at this; rw [← this]; ext i j; simp
  have gs : star J*G=G*star J := by have := congrArg star g; rwa [star_mul,star_mul,Gs] at this
  have Kt : Kᵀ*star J=star J*K := by
    calc _ = star J*(J*Kᵀ)*star J := by rw [← mul_assoc,JJ,one_mul]
      _ = _ := by rw [← KJ,mul_assoc,mul_assoc,JJ',mul_one]
  have CV : star J*G*(G*K)=star J*K := by rw [mul_assoc,← mul_assoc G,GG,one_mul]
  have cs : (star J).map star=-J := by rw [← k]; ext i j; simp
  have ccm : ∀ X Y : Matrix n n ℂ, (X*Y).map star=X.map star*Y.map star := fun X Y => cc_mul X Y
  have Gu : G ∈ unitary (Matrix n n ℂ) := ⟨by rw [Gs,GG],by rw [Gs,GG]⟩
  have Ku : K ∈ unitary (Matrix n n ℂ) := ⟨by rw [Ks,KK],by rw [Ks,KK]⟩
  have r := pfaffian_ratio e (C:=star J*G) (J:=J) (V:=G*K)
    (by rw [transpose_mul,Gt,Jc,mul_neg,gs]) ((unitary _).mul_mem (Unitary.star_mem u) Gu) ((unitary _).mul_mem Gu Ku)
    (by rw [CV,transpose_mul,Gt,gs,mul_assoc,← mul_assoc G G,GG,one_mul,Kt])
    (by
      rw [CV,ccm,cs,show K.map star=Kᵀ by rw [show K.map star=(star K)ᵀ from rfl,Ks],neg_mul,← KJ,k,neg_mul,neg_mul,
        ← mul_assoc,JJ',one_mul])
    (by rw [ccm,cs,hG,chirality_real,← hG,k,neg_mul,neg_mul,neg_mul,← mul_assoc,JJ',one_mul,g])
  have I : interpolation (G*K) 0=(1/2:ℝ) • (1+G*K) := by unfold interpolation; norm_num
  have M : mixture (cutM s) (positiveModes H)=(1/2:ℝ) • (1+G*K) := by
    have q : cutM s=(1/2:ℝ) • (1+G) := by rw [hG,chirality_cut]; module
    unfold mixture positiveModes
    rw [q,← hK]
    simp only [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,smul_add,smul_sub]
    module
  have p := positive_projection sa h0
  have l := overlap_determinant s p k u (positive_symmetry sa c) (by
    rw [cut_real]
    have q : cutM s=(1/2:ℝ) • (1+G) := by rw [hG,chirality_cut]; module
    rw [q,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,g,one_mul,mul_one])
  rw [M] at l
  rw [I] at r
  unfold filledState
  rw [hG,chirality_modes,← hG]
  have z : 0 ≤ det ((1/2:ℝ) • (1+G*K)) := r.2 ▸ pow_nonneg r.1 2
  refine square_unique l.1 r.1 ?_
  rw [l.2,r.2]; exact Complex.norm_of_nonneg' z

lemma spectral_aeval (V : UNI n) (d : n → ℝ) (p : Polynomial ℝ) : Polynomial.aeval (spectral V d) p = spectral V fun i => p.eval (d i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,hp,hq,spectral_add]; congr 1; funext i; simp
  | monomial k a =>
    rw [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,spectral_pow,spectral_smul]
    congr 1; funext i; simp
lemma sign_spectral (V : UNI n) (d : n → ℝ) : cfc Real.sign (spectral V d) = spectral V fun i => Real.sign (d i) := by
  classical
  have sa := spectral_adjoint V d
  have fin : (spectrum ℝ (spectral V d)).Finite := Matrix.finite_real_spectrum
  let S : Finset ℝ := fin.toFinset ∪ Finset.univ.image d
  let p := Lagrange.interpolate S id Real.sign
  have ev : ∀ x ∈ S, p.eval x=Real.sign x := fun x hx => Lagrange.eval_interpolate_at_node Real.sign (Set.injOn_id _) hx
  have a : cfc Real.sign (spectral V d)=Polynomial.aeval (spectral V d) p := by
    rw [← cfc_polynomial _ _ sa]
    exact cfc_congr fun x hx => (ev x (Finset.mem_union_left _ (fin.mem_toFinset.mpr hx))).symm
  rw [a,spectral_aeval]
  congr 1; funext i
  exact ev _ (Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_univ i)))
lemma modes_spectral (V : UNI n) (d : n → ℝ) (h : ∀ i, d i ≠ 0) :
    positiveModes (spectral V d) = twist V (cutM (Finset.univ.filter fun i => 0 < d i)) := by
  unfold positiveModes
  rw [sign_spectral,← spectral_one V,spectral_add,spectral_smul]
  unfold spectral; congr 1
  ext i j; by_cases k : i=j
  · subst k
    rcases lt_or_gt_of_ne (h i) with q | q
    · simp [cutM,Real.sign_of_neg q,not_lt.mpr q.le]
    · simp [cutM,Real.sign_of_pos q,q]; norm_num
  · simp [cutM,k]
/-- **The phase convention.** The filled state has norm one, its scalar product with the pair state of `J` is one, and in every
orthonormal basis `V` of eigenvectors of `H` it is a phase times the wedge product of the eigenvectors with positive eigenvalue.
These properties determine it. -/
theorem filledState_spec {H J : Matrix n n ℂ} (hH : H.IsHermitian) (h0 : IsUnit H)
    (k : Jᵀ=-J) (u : J ∈ unitary (Matrix n n ℂ)) (c : H*J=J*H.map star) :
    ‖filledState J H‖=1 ∧ inner ℂ (filledState J H) (pairWave J)=(1:ℂ) ∧
    ∀ (V : UNI n) (d : n → ℝ), H*V.val=V.val*diagonal (fun i => (d i:ℂ)) →
      ∃ z : ℂ, ‖z‖=1 ∧ filledState J H=z • wedge V.val (Finset.univ.filter fun i => 0 < d i) := by
  have sa : IsSelfAdjoint H := hH
  have p := positive_projection sa h0
  have cc := positive_symmetry sa c
  refine ⟨filled_norm p k u cc,filled_phase p k u cc,fun V d e => ?_⟩
  have v2 : V.val*star V.val=1 := V.property.2
  have v1 : star V.val*V.val=1 := V.property.1
  have s : H=spectral V d := by
    unfold spectral; rw [twist_formula,← e,mul_assoc,v2,mul_one]
  have nz : ∀ i, d i≠0 := fun i z => by
    have t : det H=0 := by
      rw [s,spectral,twist_formula,det_mul,det_mul,det_diagonal,Finset.prod_eq_zero (Finset.mem_univ i) (by rw [z]; simp),mul_zero,zero_mul]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h0).ne_zero t
  have m : positiveModes H=twist V (cutM (Finset.univ.filter fun i => 0 < d i)) := by rw [s]; exact modes_spectral V d nz
  refine ⟨_,?_,by unfold filledState; rw [m]; exact filled_basis V _ J⟩
  rw [m] at cc
  exact pf_unit _ ⟨congrC (star V) J,congr_unitary (star V) u⟩ (skew_form (A:=(star V).val) k) (basis_commute V _ cc)
end Main

section Lattice
variable {N : ℕ+}
/-- An order of the gluino components. It is used to define the Fock space, and the results do not depend on it. -/
noncomputable instance componentOrder : LinearOrder (Component N) :=
  let l : LinearOrder (Component N) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  { l with
    toDecidableEq := inferInstance
    compare_eq_compareOfLessAndEq := by
      have h : (inferInstance : DecidableEq (Component N))=l.toDecidableEq := Subsingleton.elim _ _
      rw [h]; exact l.compare_eq_compareOfLessAndEq }
/-- The state in which the eigenvectors of the hermitian Wilson operator with positive eigenvalue are filled. -/
def gluinoState (cut : Lattice N) (U : GaugeField N) : Wave (Component N) := filledState (onSpin realForm) (hermitianWilson cut U)
/-- The state in which the components of positive chirality are filled. It does not depend on the gauge field. -/
def chiralState (N : ℕ+) : Wave (Component N) := filledState (onSpin realForm) (onSpin gammaFive)

lemma five_chirality : onSpin (N:=N) gammaFive=chirality (Finset.univ.filter fun p : Component N => p.2.1.val < 2) := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  by_cases hx : x=y
  · subst hx
    by_cases ha : a=b
    · subst ha
      fin_cases s <;> fin_cases t <;> simp [onSpin,gammaFive,chirality]
    · simp [onSpin,chirality,ha]
  · simp [onSpin,chirality,hx]
lemma real_skew : (onSpin (N:=N) realForm)ᵀ=-onSpin realForm := by
  rw [spin_transpose,← spin_neg]; congr 1
  ext s t; fin_cases s <;> fin_cases t <;> simp [realForm]
lemma real_star : star (onSpin (N:=N) realForm)=-onSpin realForm := by
  have : (onSpin (N:=N) realForm).map star=onSpin realForm := by
    rw [spin_conj]; congr 1; ext s t; fin_cases s <;> fin_cases t <;> simp [realForm]
  rw [← real_skew]; ext p q; exact congrFun (congrFun this q) p
lemma real_unitary : onSpin (N:=N) realForm ∈ unitary (FieldOp N) := by
  have a : star (onSpin (N:=N) realForm)*onSpin realForm=1 := by
    rw [real_star,← real_skew,spin_transpose,spin_mul,real_unit,spin_one]
  exact ⟨a,mul_eq_one_comm.mp a⟩
lemma real_five : star (onSpin (N:=N) realForm)*onSpin gammaFive=-onSpin chargeConj := by
  rw [real_star,neg_mul,spin_mul]; congr 2
  ext s t; fin_cases s <;> fin_cases t <;> simp [realForm,gammaFive,chargeConj,Matrix.mul_apply,Fin.sum_univ_four]
lemma pfaffian_neg {ι n : Type*} [Fintype ι] [DecidableEq ι] (e : ι × Bool ≃ n) (A : Matrix n n ℂ) :
    pfaffian e (-A)=(-1)^Fintype.card ι*pfaffian e A := by
  unfold pfaffian; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.neg_apply]
  rw [Finset.prod_neg,Finset.card_univ]; ring
lemma hermitian_unit (cut : Lattice N) (U : GaugeField N) (h : Regular U) : IsUnit (hermitianWilson cut U) := by
  have s := YM.CF.Lat.band adjointHom U cut (plaq_regular U h)
  rw [hermitian_is] at s
  have a := s.polar_square
  have b := s.margin
  have c : (0 : FieldOp N) < 1 := zero_lt_one
  have p : (hermitianWilson cut U^2).PosDef := by
    have q := Matrix.le_iff.mp b
    have r : ((1/2:ℝ) • (1 : FieldOp N)).PosDef := Matrix.PosDef.smul Matrix.PosDef.one (by norm_num)
    have := r.add_posSemidef q
    rwa [add_sub_cancel] at this
  exact (isUnit_pow_iff two_ne_zero).mp p.isUnit
lemma hermitian_conj (cut : Lattice N) (U : GaugeField N) :
    hermitianWilson cut U*onSpin realForm=onSpin realForm*(hermitianWilson cut U).map star := by
  have m : ∀ A B : FieldOp N, (A*B).map star=A.map star*B.map star := fun A B => cc_mul A B
  unfold hermitianWilson
  rw [m,spin_conj,five_conj,mul_assoc,← wilson_conj,← mul_assoc,← mul_assoc,spin_mul,spin_mul,five_real]
/-- **The gluino integral as a scalar product.** On regular gauge fields the scalar product of the fixed vector `chiralState N` with
the filled state of the hermitian Wilson operator is the Pfaffian of `C D` divided by the Pfaffian of `C`, for the overlap operator
`D`. This is the expression that Step 3 uses. -/
theorem gluino_filled (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    inner ℂ (chiralState N) (gluinoState cut U)=
      pfaffian (pairs N) (onSpin chargeConj*overlap cut U)/pfaffian (pairs N) (onSpin chargeConj) := by
  have a := filled_pfaffian (pairs N) (Finset.univ.filter fun p : Component N => p.2.1.val < 2) (H:=hermitianWilson cut U)
    (J:=onSpin realForm) (step02 cut U h).1 (hermitian_unit cut U h) real_skew real_unitary (hermitian_conj cut U)
    (by rw [← five_chirality,spin_mul,spin_mul,five_real])
  rw [← five_chirality,real_five,neg_mul,pfaffian_neg,pfaffian_neg] at a
  refine a.trans (mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
end Lattice

/-! ## The place of the sign change -/
/-- The functional calculus of two hermitian matrices respects every linear map between them. -/
lemma cfc_carry {n : Type*} [Fintype n] [DecidableEq n] {A B C : Matrix n n ℂ} (a : IsSelfAdjoint A) (b : IsSelfAdjoint B)
    (h : A*C=C*B) (f : ℝ → ℝ) : cfc f A*C=C*cfc f B := by
  classical
  have fa : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
  have fb : (spectrum ℝ B).Finite := Matrix.finite_real_spectrum
  let S : Finset ℝ := fa.toFinset ∪ fb.toFinset
  let p := Lagrange.interpolate S id f
  have ev : ∀ x ∈ S, p.eval x=f x := fun x hx => Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx
  have ea : cfc f A=Polynomial.aeval A p := by
    rw [← cfc_polynomial _ _ a]
    exact cfc_congr fun x hx => (ev x (Finset.mem_union_left _ (fa.mem_toFinset.mpr hx))).symm
  have eb : cfc f B=Polynomial.aeval B p := by
    rw [← cfc_polynomial _ _ b]
    exact cfc_congr fun x hx => (ev x (Finset.mem_union_right _ (fb.mem_toFinset.mpr hx))).symm
  rw [ea,eb]; exact intertwine_aeval h p
section Seam
variable {N : ℕ+}
/-- In one direction: the sign that moves the sign change of the field from the hop at `c` to the hop at `c'`. -/
def seamSign (c c' t : ZMod N.val) : ℂ := if (t-c-1).val ≤ (c'-c-1).val then -1 else 1
lemma seam_square (c c' t : ZMod N.val) : seamSign c c' t*seamSign c c' t=1 := by unfold seamSign; split_ifs <;> simp
lemma seam_step (c c' t : ZMod N.val) :
    seamSign c c' t*(if t=c then -1 else 1)*seamSign c c' (t+1)=if t=c' then -1 else 1 := by
  haveI : NeZero N.val := ⟨N.ne_zero⟩
  have np := N.pos
  have b1 := (t-c-1).val_lt
  have b2 := (c'-c-1).val_lt
  have e1 : t+1-c-1=(t-c-1)+1 := by ring
  have s0 : ((t-c-1)+1).val=((t-c-1).val+1)%N.val := by
    rw [ZMod.val_add,ZMod.val_one_eq_one_mod]; simp
  have s : ((t-c-1)+1).val=if (t-c-1).val=N.val-1 then 0 else (t-c-1).val+1 := by
    rw [s0]; split_ifs with h
    · rw [h,Nat.sub_add_cancel np,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have h1 : t=c ↔ (t-c-1).val=N.val-1 := by
    have a : t=c ↔ ((t-c-1)+1).val=0 := by
      rw [ZMod.val_eq_zero]; constructor <;> intro h <;> linear_combination h
    rw [a,s]; split_ifs with h <;> simp [h]
  have h2 : t=c' ↔ (t-c-1).val=(c'-c-1).val := by
    rw [(ZMod.val_injective _).eq_iff]; constructor <;> intro h <;> linear_combination h
  unfold seamSign
  rw [e1,s]
  simp only [h1,h2]
  generalize (t-c-1).val=u at *
  generalize (c'-c-1).val=k at *
  split_ifs <;> first | omega | simp
/-- The diagonal matrix of signs that moves the sign change of the fermion from `cut` to `cut'`. -/
def seamMove (cut cut' : Lattice N) : FieldOp N := diagonal fun p => ∏ i, seamSign (cut i) (cut' i) (p.1 i)
variable (cut cut' : Lattice N) (U : GaugeField N)
lemma move_square : seamMove cut cut'*seamMove cut cut'=1 := by
  unfold seamMove
  rw [diagonal_mul_diagonal]
  simp_rw [← Finset.prod_mul_distrib,seam_square,Finset.prod_const_one]
  exact diagonal_one
lemma move_star : star (seamMove cut cut')=seamMove cut cut' := by
  unfold seamMove
  rw [star_eq_conjTranspose,diagonal_conjTranspose]; congr 1; funext p
  rw [Pi.star_apply,star_prod]; refine Finset.prod_congr rfl fun i _ => ?_
  unfold seamSign; split_ifs <;> simp
lemma move_spin (A : Matrix (Fin 4) (Fin 4) ℂ) : seamMove cut cut'*onSpin A=onSpin A*seamMove cut cut' := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  simp only [seamMove,diagonal_mul,mul_diagonal]
  by_cases h : x=y
  · subst h; ring
  · simp [onSpin,h]
lemma move_hopping (i : Fin 4) : seamMove cut cut'*hopping cut U i*seamMove cut cut'=hopping cut' U i := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  simp only [seamMove,diagonal_mul,mul_diagonal,hopping,of_apply]
  by_cases h : x+unitStep i=y
  swap
  · simp [h]
  subst h
  rw [if_pos rfl,if_pos rfl]
  have k : (∏ j, seamSign (cut j) (cut' j) (x j))*(if x i=cut i then -1 else 1)*∏ j, seamSign (cut j) (cut' j) ((x+unitStep i : Lattice N) j)=
      if x i=cut' i then -1 else 1 := by
    rw [mul_right_comm,← Finset.prod_mul_distrib,Finset.prod_eq_single i]
    · rw [mul_right_comm,Pi.add_apply,unitStep,Pi.single_eq_same]; exact seam_step _ _ _
    · intro j _ hj
      rw [Pi.add_apply,unitStep,Pi.single_eq_of_ne hj,add_zero]; exact seam_square _ _ _
    · simp
  rw [← k]; ring
lemma move_conj {A B : FieldOp N} (h : seamMove cut cut'*A*seamMove cut cut'=B) : seamMove cut cut'*star A*seamMove cut cut'=star B := by
  rw [← h,star_mul,star_mul,move_star,mul_assoc]
lemma move_wilson : seamMove cut cut'*wilson cut U*seamMove cut cut'=wilson cut' U := by
  set S := seamMove cut cut' with hS
  have ss : S*S=1 := move_square cut cut'
  unfold wilson
  rw [mul_add,add_mul,mul_neg,neg_mul,mul_one,ss,Finset.mul_sum,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have a : S*hopping cut U i*S=hopping cut' U i := move_hopping cut cut' U i
  have b : S*star (hopping cut U i)*S=star (hopping cut' U i) := move_conj cut cut' a
  have g : S*onSpin (gamma i)=onSpin (gamma i)*S := move_spin cut cut' _
  rw [mul_add,add_mul,mul_sub,sub_mul,mul_one,ss,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,a,b,← mul_assoc,g,mul_assoc (onSpin _),
    mul_assoc (onSpin _),mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,a,b]
lemma move_hermitian : seamMove cut cut'*hermitianWilson cut U*seamMove cut cut'=hermitianWilson cut' U := by
  unfold hermitianWilson
  rw [← mul_assoc,move_spin,mul_assoc,mul_assoc,← mul_assoc (seamMove _ _),move_wilson]
lemma move_overlap (h : Regular U) : seamMove cut cut'*overlap cut U*seamMove cut cut'=overlap cut' U := by
  set S := seamMove cut cut' with hS
  have ss : S*S=1 := move_square cut cut'
  have u : S ∈ unitary (FieldOp N) := by constructor <;> rw [hS,move_star,← hS,ss]
  have c : S*cfc Real.sign (hermitianWilson cut U)*S=cfc Real.sign (hermitianWilson cut' U) := by
    have e := cfc_carry (step02 cut' U h).1 (step02 cut U h).1 (C:=S)
      (by rw [← move_hermitian cut cut' U,← hS,mul_assoc,ss,mul_one]) Real.sign
    rw [← e,mul_assoc,ss,mul_one]
  unfold overlap
  rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,ss,← mul_assoc,hS,move_spin,← hS,mul_assoc,mul_assoc,← mul_assoc S,c]
/-- The gluino integral does not depend on the place where the fermion changes sign. -/
theorem gluino_cut (h : Regular U) : gluinoIntegral cut U 0 0=gluinoIntegral cut' U 0 0 := by
  refine square_unique (gluino_nonneg cut U h) (gluino_nonneg cut' U h) ?_
  rw [gluino_sq cut U h,gluino_sq cut' U h,massless,massless,← move_overlap cut cut' U h,det_mul,det_mul,mul_right_comm,← det_mul,
    move_square,det_one,one_mul]
end Seam

/-! ## The fermion of the library

The library writes the adjoint representation in the basis of the symmetric square, and it uses `anticut N` for the place of the sign
change. We compare it with the overlap operator of Step 2. -/
section Link
open YM.CF.Lat YM.CF.SU YM.CF.Cube
open YM.CF.Index.Section (Carry carry_frame carry_spin spread_star spread_mul spread_one)
open scoped Kronecker
variable {N : ℕ+}
lemma basis_pair : (basis'*basis'ᵀ : Matrix Slot Slot ℂ)=-((1 : Op (Fin 1)) ⊗ₖ SU.Pair.pairing) := by
  have q := rt_sq
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a; fin_cases b
  have q : rt^2=2 := by rw [sq,q]
  fin_cases i <;> fin_cases j <;> simp [basis',basis,SU.Pair.pairing,Matrix.mul_apply,Fin.sum_univ_three] <;> ring_nf <;>
    (try simp only [Complex.I_sq,q]) <;> norm_num
/-- The change of basis on the lattice. -/
def matterBasis (N : ℕ+) : Matrix (Tx N Slot) (Component N) ℂ := Index.Section.spread N basis'
lemma matter_star : (matterBasis N)ᴴ*matterBasis N=1 := by unfold matterBasis; rw [spread_star,spread_mul,basis_iso]; exact spread_one N
lemma matter_star' : matterBasis N*(matterBasis N)ᴴ=1 := by unfold matterBasis; rw [spread_star,spread_mul,basis_co]; exact spread_one N
lemma matter_transpose : (matterBasis N)ᵀ=Index.Section.spread N basis'ᵀ := by
  ext ⟨x,s,i⟩ ⟨y,t,j⟩
  unfold matterBasis
  by_cases e : y=x
  · subst e; by_cases f : t=s
    · subst f; simp [Index.Section.spread]
    simp [Index.Section.spread,f,Ne.symm f]
  simp [Index.Section.spread,e,Ne.symm e]
/-- The charge conjugation of the library in the basis of the adjoint representation. It is constant. -/
lemma matter_pair (v : YM.Lattice.Site N → Lat.Vect) : Cfield v= -(matterBasis N*onSpin (N:=N) realForm*(matterBasis N)ᵀ) := by
  have c : spin N Slot spinJ*matterBasis N=matterBasis N*spin N (Fin 3) spinJ := carry_spin basis' spinJ
  have e : onSpin (N:=N) realForm=spin N (Fin 3) spinJ := (spin_is spinJ).symm
  rw [e,← c,matter_transpose,Matrix.mul_assoc]
  unfold matterBasis
  rw [spread_mul,basis_pair]
  ext ⟨x,s,i⟩ ⟨y,t,j⟩
  rw [Matrix.neg_apply,spin,Index.Section.jump_spread]
  simp only [Cfield,jump_apply,Matrix.of_apply,Equiv.refl_apply,localPair]
  by_cases h : x=y
  · rw [if_pos h,if_pos h,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    simp [SU.Pair.fullM,SU.Pair.pairM,Matrix.kroneckerMap_apply]
  · rw [if_neg h,if_neg h,neg_zero]
lemma mixture_sign {n : Type*} [Fintype n] [DecidableEq n] (G K : Matrix n n ℂ) :
    mixture ((1/2:ℝ) • (1+G)) ((1/2:ℝ) • (1+K))=(1/2:ℝ) • (1+G*K) := by
  unfold mixture
  simp only [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,smul_add,smul_sub]
  module
variable (V : Bkg N) (cut : Lattice N) (h : PlaqBound matter V (1/60)) (g : PlaqBound adE V (1/60))
include h g
lemma matter_modes : projector (frame matter V cut).H*matterBasis N=matterBasis N*positiveModes (hermitianWilson cut fun e => ofE (V e)) := by
  have c : projector (frame matter V cut).H*matterBasis N=matterBasis N*projector (frame adE V cut).H :=
    (carry_frame matter adE basis' basis_turn cut V).projector (band matter V cut h) (band adE V cut g)
  rw [c]; congr 1
  have a : (frame adE V cut).H=hermitianWilson cut fun e => ofE (V e) := hermitian_is cut fun e => ofE (V e)
  unfold projector positiveModes
  rw [polarity_is (band adE V cut g),a]
lemma matter_conj (v : YM.Lattice.Site N → Lat.Vect) :
    projector (frame matter V cut).H*Cfield v=Cfield v*cc (projector (frame matter V cut).H) := by
  set P := projector (frame matter V cut).H with hP
  set Q := positiveModes (hermitianWilson cut fun e => ofE (V e)) with hQ
  set B := matterBasis N with hB
  have r : Regular (fun e => ofE (V e)) := regular_of V g
  have m : P*B=B*Q := matter_modes V cut h g
  have q : Q*onSpin realForm=onSpin realForm*Q.map star := positive_symmetry (step02 cut _ r).1 (hermitian_conj cut _)
  have t : Q.map star*Bᵀ=Bᵀ*cc P := by
    have a : B*Q*Bᴴ=P := by rw [← m,Matrix.mul_assoc,matter_star',Matrix.mul_one]
    have b : cc P=B.map star*Q.map star*Bᵀ := by
      rw [← a]
      change ((B*Q*Bᴴ)ᴴ)ᵀ=_
      rw [conjTranspose_mul,conjTranspose_mul,transpose_mul,transpose_mul,conjTranspose_conjTranspose]; rfl
    have d : Bᵀ*B.map star=1 := by
      have := congrArg transpose (matter_star (N:=N))
      rw [transpose_mul,transpose_one] at this; exact this
    rw [b,← Matrix.mul_assoc,← Matrix.mul_assoc,d,Matrix.one_mul]
  rw [matter_pair,← hB,Matrix.mul_neg,Matrix.neg_mul]; congr 1
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,m,Matrix.mul_assoc B Q,q,Matrix.mul_assoc _ _ (cc P),← t]
  simp only [Matrix.mul_assoc]
lemma matter_det : det (mixture (cutM (upperP N)) (projector (frame matter V cut).H))=det (overlap cut fun e => ofE (V e)) := by
  have m := matter_modes V cut h g
  have s : cutM (upperP N)*matterBasis N=matterBasis N*spin N (Fin 3) (cutM plusHalf) := by
    rw [plane_diag]; exact carry_spin basis' _
  have u : spin N (Fin 3) (cutM plusHalf)=(1/2:ℝ) • (1+onSpin (N:=N) gammaFive) := by
    rw [spin_is]
    ext ⟨x,s,a⟩ ⟨y,t,b⟩
    by_cases k : x=y
    · subst k
      by_cases l : a=b
      · subst l
        fin_cases s <;> fin_cases t <;> simp [onSpin,gammaFive,cutM,plusHalf,Matrix.one_apply] <;> norm_num
      · simp [onSpin,l]
    · simp [onSpin,k]
  have c : mixture (cutM (upperP N)) (projector (frame matter V cut).H)*matterBasis N=
      matterBasis N*mixture (spin N (Fin 3) (cutM plusHalf)) (positiveModes (hermitianWilson cut fun e => ofE (V e))) :=
    (Carry.mul s m).add ((Carry.one.sub s).mul (Carry.one.sub m))
  have d : mixture (cutM (upperP N)) (projector (frame matter V cut).H)=
      matterBasis N*mixture (spin N (Fin 3) (cutM plusHalf)) (positiveModes (hermitianWilson cut fun e => ofE (V e)))*(matterBasis N)ᴴ := by
    rw [← c,Matrix.mul_assoc,matter_star',Matrix.mul_one]
  rw [d,Matrix.det_conj_of_mul_eq_one matter_star' matter_star,u,positiveModes,mixture_sign]; rfl
end Link

set_option synthInstance.maxSize 8000
section Library
open YM.CF.Lat YM.CF.SU YM.CF.Cube YM.CF.Tulip YM.CF.Dial YM.CF.Spire YM.CF.Brace YM.CF.Paige YM.CF.Phase YM.CF.Drapes
open YM.CF.Scroll (keepC swayX cSignX)
section Static
variable {N : ℕ+}
lemma love_det (A : Op (Model N)) : det (love N A)=det A := Matrix.det_submatrix_equiv_self (helix N) A
lemma links_regular {W : Bkg (More N)} {e : ℝ} (he : 0 ≤ e) (hs : 256*e ≤ 1/60) (g : Guard W e) :
    PlaqBound matter (links W) (1/60) ∧ PlaqBound adE (links W) (1/60) := by
  have c := ((g.children he).shrink hs).2
  exact ⟨c,fun x i j hij => (part_near _ _ _ basis_iso (basis_turn _)).trans (c x i j hij)⟩
/-- **The state of the library.** `coneP j M W x` is the state in which the eigenvectors of the hermitian Wilson operator of the links
`links W` with positive eigenvalue are filled, for the mass that belongs to `M = 1`. It has norm one, and its scalar product with the fixed
vector `mateK N` is the gluino integral. -/
theorem library_filled {W : Bkg (More N)} {e : ℝ} (he : 0 ≤ e) (hs : 256*e ≤ 1/60) (g : Guard W e) (x : Stun N) (M : Male) (hM : M.val=1) (j : ℕ)
    (cut : Lattice N) :
    ‖coneP j M W x‖=1 ∧ inner ℂ (mateK N) (coneP j M W x)=gluinoIntegral cut (fun a => ofE (links W a)) 0 0 := by
  obtain ⟨h,a⟩ := links_regular he hs g
  have r : Regular (fun a => ofE (links W a)) := regular_of _ a
  have s := band matter (links W) (anticut N) h
  set P := projector (frame matter (links W) (anticut N)).H with hP
  have e1 : spar j M W=love N P := by
    unfold spar funde; rw [if_pos hM]
    change projector (dome N (profile W))=_
    rw [dome_kernel,oriented_love s]
  have p : IsStarProjection (love N P) := by
    have := s.projection
    exact ⟨by unfold IsIdempotentElem; rw [← map_mul,this.isIdempotentElem.eq],by rw [isSelfAdjoint_iff,← map_star,this.isSelfAdjoint.star_eq]⟩
  have sk : (postC x)ᵀ=-postC x := starC _ fun i => hookN ..
  have cj : love N P*postC x=postC x*cc (love N P) := by
    have := congrArg (love N) (matter_conj (links W) (anticut N) h a (hook x ∘ node))
    rw [map_mul,map_mul] at this; exact this
  have ct : cutM (Tset N)=love N (cutM (upperP N)) := (touchP N).symm
  have fx : filled (cutM (Tset N)) (postC x)=mateK N := by rw [← touchP]; exact constB _ fun i => hookN ..
  have l := overlap_determinant (Tset N) p sk (LxxX x) cj (by rw [cut_real]; exact (stoneQ x).eq)
  rw [fx] at l
  have dt : det (mixture (cutM (Tset N)) (love N P))=det (overlap (anticut N) fun a => ofE (links W a)) := by
    have : mixture (cutM (Tset N)) (love N P)=love N (mixture (cutM (upperP N)) P) := by
      unfold mixture; rw [ct]; simp only [map_add,map_mul,map_sub,map_one]
    rw [this,love_det,matter_det (links W) (anticut N) h a]
  rw [dt] at l
  have q := gluino_sq (anticut N) _ r 0
  rw [massless] at q
  have n0 := gluino_nonneg (anticut N) _ r
  unfold coneP
  rw [e1]
  refine ⟨filled_norm p sk (LxxX x) cj,?_⟩
  rw [gluino_cut cut (anticut N) _ r]
  refine square_unique l.1 n0 ?_
  rw [l.2,q]; exact Complex.norm_of_nonneg' (q ▸ pow_nonneg n0 2)
end Static
/-! ### The phases

The library multiplies the filled state by phases that make it continuous for a pairing that depends on an auxiliary field. For the
adjoint representation the pairing is constant, and all these phases are one. -/
section Phase
variable {m B : ℕ+} {j : ℕ} {e p q : ℝ} {M : Male}
/-- The pairing of the adjoint representation is constant, so the state does not depend on the auxiliary field. -/
lemma cone_const {N : ℕ+} (W : Bkg (More N)) (x y : Stun N) : coneP j M W x=coneP j M W y := rfl
lemma glide_zero {N : ℕ+} {F : Bkg (More N) → Stun N → Stun N → ℂ} (f : Cane N j M e p F) {W : Bkg (More N)} (g : Guard W e) {y z : Stun N}
    (k : glideV W p y z) : F W y z=0 := by
  obtain ⟨H,hc,h0,h1,hs⟩ := k
  have i0 : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have i1 : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have sy : Slow W (hook y) p := h0 ▸ hs 0 i0
  have c : ContinuousOn (fun t : ℝ => F W y (H t)) (Set.Icc 0 1) :=
    f.cap.comp (f:=fun t : ℝ => (W,y,H t)) (continuousOn_const.prodMk (continuousOn_const.prodMk hc)) fun t ht => ⟨g,sy,hs t ht⟩
  have E : ∀ t ∈ Set.Icc (0:ℝ) 1, Complex.exp (F W y (H t))=Complex.exp 0 := fun t ht => by
    have r := f.rhythm W g y sy (H t) (hs t ht)
    rw [cone_const W (H t) y] at r
    rw [Complex.exp_zero]
    have := r.1.trans (one_smul ℂ _).symm
    exact smul_left_injective ℂ r.2 this
  have z0 : F W y (H 0)=0 := by rw [h0]; exact add_eq_left.mp (f.spore W g y sy y sy y sy)
  have := carry_log isPreconnected_Icc c (continuousOn_const (c:=(0:ℂ))) 0 i0 E z0 1 i1
  rw [← h1]; exact this
lemma cost_zero {N : ℕ+} {F : Bkg (More N) → Stun N → Stun N → ℂ} (f : Cane N j M e p F) (t : truckV N q p e) (hq : q ≤ p) {W : Bkg (More N)}
    (g : Guard W e) {y z : Stun N} (sy : Slow W (hook y) q) (sz : Slow W (hook z) q) : F W y z=0 := by
  obtain ⟨v,a,b⟩ := t W g y sy z sz
  have sy' : Slow W (hook y) p := fun i k => (sy i k).trans_le hq
  have sz' : Slow W (hook z) p := fun i k => (sz i k).trans_le hq
  have sv : Slow W (hook v) p := by
    obtain ⟨H,-,-,h1,hs⟩ := a; exact h1 ▸ hs 1 ⟨zero_le_one,le_rfl⟩
  have := f.spore W g y sy' z sz' v sv
  rw [glide_zero f g a,glide_zero f g b,add_zero] at this; exact this
variable {F : Duet m B} {q r : ℝ}
lemma song_zero (f : Cane (CSide m B) j M e p F) (t : truckV (CSide m B) q p e) (hq : q ≤ p) (hr : r ≤ q) (room : enoughV B e r) (he : 0 ≤ e)
    {U : Skin m B} (g : Guard U e) {X : Sheen m B} (s : Slow U (hook X) q) : song m B F U X=0 := by
  unfold song
  rw [show herald m B F U X=0 from funext fun v => ?_]
  · simp
  · unfold herald
    by_cases z : law m B U v=0
    · rw [z]; simp
    · have k := starK room he g (law_rich m B U v z)
      rw [cost_zero f t hq g (fun a i => (k a i).trans_le hr) s]; simp
lemma hum_zero (f : Cane (CSide m B) j M e p F) (t : truckV (CSide m B) q p e) (hq : q ≤ p) (hr : r ≤ q) (room : enoughV B e r) (he : 0 ≤ e)
    {U : Skin m B} (g : Guard U e) {X : Sheen m B} (s : Slow U (hook X) q) : hum m B F U X=0 := by
  unfold hum
  rw [Finset.sum_eq_zero,mul_zero]
  intro i _
  rw [song_zero f t hq hr room he (U:=flashA i U) (X:=fireA i X) (keepC (xtra i.charge) (castX i) _ e g)
    (swayX (xtra i.charge) (castX i) _ _ q s)]
  unfold payZ; cases wageZ i <;> simp [cSignX]
lemma candle_zero (f : Cane (CSide m B) j M e p F) (t : truckV (CSide m B) q p e) (hq : q ≤ p) (hr : r ≤ q) (room : enoughV B e r) (he : 0 ≤ e)
    {U : Skin m B} (g : Guard U e) : candle m B F U=0 := by
  have s : Slow U (hook (starfish m B U (cue_from U).choose)) q := fun a i => (starK room he g (cue_from U).choose_spec a i).trans_le hr
  unfold candle
  simp only [hum_zero f t hq hr room he g s,song_zero f t hq hr room he g s]; simp [zen]
end Phase
section Flow
variable {m B : ℕ+} {j : ℕ} {e : ℝ} {L : ℕ+} {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} (P : Grasp Y B e) (K : Pearl P)
include K
/-- The vector `changeM` of the library is the filled state itself, without a phase. -/
theorem change_state (hm : P.roundZ ≤ (CSide m B).val) {U : Skin m B} (g : Guard U e) (M : Male) (hM : M.val=1) (x : Stun (CSide m B)) :
    changeM P U M=coneP j M U x := by
  have f := P.couture hm M
  have t := truckW (K.tick m) P.p P.small
  have hq : K.q ≤ P.p := K.roof.trans P.small
  have s : Slow U (hook (starfish m B U (cue_from U).choose)) K.q :=
    fun a i => (starK K.ample P.baseY.1 g (cue_from U).choose_spec a i).trans_le K.wide
  unfold changeM chant rootsD
  rw [candle_zero f t hq K.wide K.ample P.baseY.1 g,song_zero f t hq K.wide K.ample P.baseY.1 g s,neg_zero,Complex.exp_zero,one_smul,one_smul]
  unfold sized
  rw [(library_filled P.baseY.1 P.baseY.2.1 g _ M hM j 0).1]; simp; rfl
/-- **The vector of the flow and the Pfaffian.** Let every plaquette of `U` be close to one (`Guard U e`) and the lattice large enough for the
bounds `P` of the library. The component of the vector `changeM P U` along the fixed vector `mateK` is the Pfaffian of `C D` divided by the
Pfaffian of `C`. Here `D` is the overlap operator of the fermion links of `U`, and `cut` is an arbitrary place of the sign change. -/
theorem change_pfaffian (hm : P.roundZ ≤ (CSide m B).val) {U : Skin m B} (g : Guard U e) (M : Male) (hM : M.val=1) (cut : Lattice (CSide m B)) :
    inner ℂ (mateK (CSide m B)) (changeM P U M)=
      pfaffian (pairs _) (onSpin chargeConj*overlap cut (fermionLinks fun a => ofE (U a)))/pfaffian (pairs (CSide m B)) (onSpin chargeConj) := by
  rw [change_state P K hm g M hM (vacuumW _),(library_filled P.baseY.1 P.baseY.2.1 g _ M hM j cut).2,gluinoIntegral,add_zero,massless]
  have : (fun a => ofE (links U a))=fermionLinks fun a => ofE (U a) := links_is fun a => ofE (U a)
  rw [this]
/-- **The same statement for the gauge fields of the target theorem.** The condition on the plaquettes is explicit. `beamZ` is the scalar
product with the fixed vector. The place of the sign change is the one of the target theorem. -/
theorem library_pfaffian (he : 0 < e) (hm : P.roundZ ≤ (CSide m B).val) (U : GaugeField (CSide m B*2))
    (hU : ∀ x i j, i ≠ j → ‖(plaquette U x i j).val-1‖ ≤ e/2) :
    Scree.beamZ (CSide m B) (changeM P (fun a => toE (U a)) Vale.babyM)=
      pfaffian (pairs (CSide m B)) (onSpin chargeConj*overlap (opposite _) (fermionLinks U))/pfaffian (pairs (CSide m B)) (onSpin chargeConj) :=
  change_pfaffian P K hm (guard_of he U hU) _ rfl (opposite _)
/-- **The Berezin integral as a scalar product.** The integral over the gluino in Step 3 is the scalar product times the constant
`massIntegral`, which is not zero and does not depend on the gauge field. -/
theorem library_berezin (he : 0 < e) (hm : P.roundZ ≤ (CSide m B).val) (U : GaugeField (CSide m B*2))
    (hU : ∀ x i j, i ≠ j → ‖(plaquette U x i j).val-1‖ ≤ e/2) :
    berezin (gaussian (onSpin chargeConj*overlap (opposite _) (fermionLinks U)))=
      Scree.beamZ (CSide m B) (changeM P (fun a => toE (U a)) Vale.babyM)*massIntegral (CSide m B) := by
  have g := guard_of he U hU
  have r : Regular (fermionLinks U) := by
    have := regular_of _ (links_regular P.baseY.1 P.baseY.2.1 g).2
    rwa [links_is U] at this
  have b := gluino_berezin (opposite _) (fermionLinks U) r 0
  rw [massless] at b
  rw [b,library_pfaffian P K he hm U hU,gluinoIntegral,add_zero,massless]
end Flow
end Library
end
end Paper
