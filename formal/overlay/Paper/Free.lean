import Paper.Symmetry

/-! # The free overlap operator has no zero mode

With antiperiodic boundary conditions `D φ = 0` has only the solution `φ = 0` when every link is one. -/
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder

section Common
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
/-- Commuting maps that preserve a nonzero subspace have a common eigenvector in it. -/
lemma common_eigenvector : ∀ (k : ℕ) (T : Fin k → Module.End ℂ V) (W : Submodule ℂ V), W≠⊥ →
    (∀ i j, Commute (T i) (T j)) → (∀ i, ∀ v ∈ W, T i v ∈ W) →
    ∃ v ∈ W, v≠0 ∧ ∃ z : Fin k → ℂ, ∀ i, T i v=z i • v
  | 0, _, W, h, _, _ => by
    obtain ⟨v,hv,h0⟩ := W.ne_bot_iff.mp h
    exact ⟨v,hv,h0,Fin.elim0,fun i => i.elim0⟩
  | k+1, T, W, h, c, s => by
    haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr h
    obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue ((T 0).restrict (s 0))
    obtain ⟨w,hw⟩ := hz.exists_hasEigenvector
    let W' : Submodule ℂ V := W ⊓ Module.End.eigenspace (T 0) z
    have hw0 : (w:V) ∈ W' := ⟨w.2,Module.End.mem_eigenspace_iff.mpr (by simpa using congrArg Subtype.val hw.apply_eq_smul)⟩
    have h' : W'≠⊥ := W'.ne_bot_iff.mpr ⟨w,hw0,fun e => hw.2 (Subtype.ext e)⟩
    obtain ⟨v,hv,h0,y,hy⟩ := common_eigenvector k (fun i => T i.succ) W' h' (fun i j => c _ _) (by
      intro i v hv
      refine ⟨s _ v hv.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
      have := congrArg (fun f : Module.End ℂ V => f v) (c 0 i.succ).eq
      simp only [Module.End.mul_apply] at this
      rw [this,Module.End.mem_eigenspace_iff.mp hv.2,map_smul])
    refine ⟨v,hv.1,h0,Fin.cons z y,fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using Module.End.mem_eigenspace_iff.mp hv.2
    · simpa using hy j
end Common

variable {N : ℕ+} (cut : Lattice N)
/-- The gauge field with every link equal to one. -/
def trivialField (N : ℕ+) : GaugeField N := fun _ => 1
lemma trivial_regular : Regular (trivialField N) := by
  intro x i j _
  simp [plaquette,trivialField,adjoint_one]

lemma hop_trivial (i) (v : Component N → ℂ) (x s a) : (hopping cut (trivialField N) i *ᵥ v) (x,s,a)=
    (if x i=cut i then -1 else 1)*v (x+unitStep i,s,a) := by
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single (x+unitStep i,s,a)]
  · simp [hopping,trivialField,adjoint_one]
  · rintro ⟨y,t,b⟩ _ hn
    by_cases h : x+unitStep i=y
    · subst h
      by_cases k : s=t
      · subst k
        have : a≠b := by rintro rfl; exact hn rfl
        simp [hopping,trivialField,adjoint_one,this]
      simp [hopping,k]
    simp [hopping,h]
  simp
lemma step_self (i : Fin 4) : (unitStep i : Lattice N) i=1 := by simp [unitStep]
lemma step_other {i j : Fin 4} (h : i≠j) : (unitStep i : Lattice N) j=0 := by simp [unitStep,h.symm]
lemma hop_commute (i j) : hopping cut (trivialField N) i*hopping cut (trivialField N) j=
    hopping cut (trivialField N) j*hopping cut (trivialField N) i := by
  apply Matrix.ext_of_mulVec_single; intro p
  funext ⟨x,s,a⟩
  simp only [← Matrix.mulVec_mulVec,hop_trivial]
  by_cases h : i=j
  · subst h; rfl
  simp only [Pi.add_apply,step_other h,step_other (Ne.symm h),add_zero,add_right_comm]; ring

/-- A field that is invariant under an antiperiodic translation vanishes. -/
lemma no_constant (i) (v : Component N → ℂ) (h : hopping cut (trivialField N) i *ᵥ v=v) : v=0 := by
  have e : ∀ x s a, (if x i=cut i then -1 else 1)*v (x+unitStep i,s,a)=v (x,s,a) := by
    intro x s a; rw [← hop_trivial,h]
  haveI : NeZero N.val := ⟨N.pos.ne'⟩
  have z : ∀ x s a, x i=cut i → v (x,s,a)=0 := by
    intro x s a hx
    have go : ∀ k : ℕ, k<N.val → v (x+unitStep i+k • unitStep i,s,a)=v (x+unitStep i,s,a) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        rw [← ih (by omega),succ_nsmul,← add_assoc]
        have := e (x+unitStep i+k • unitStep i) s a
        rw [if_neg,one_mul] at this
        · exact this
        intro q
        have r : (k • (unitStep i : Lattice N)) i=(k:ZMod N.val) := by rw [Pi.smul_apply,step_self,nsmul_eq_mul,mul_one]
        simp only [Pi.add_apply,r,step_self,hx] at q
        have q : ((k+1:ℕ):ZMod N.val)=0 := by push_cast; linear_combination q
        rw [ZMod.natCast_eq_zero_iff] at q
        exact absurd (Nat.le_of_dvd (Nat.succ_pos _) q) (by omega)
    have last := go (N.val-1) (Nat.sub_lt N.pos one_pos)
    have back : x+unitStep i+(N.val-1) • unitStep i=x := by
      have : unitStep i+(N.val-1) • unitStep i=N.val • (unitStep i : Lattice N) := by
        rw [← succ_nsmul',Nat.sub_add_cancel N.pos]
      rw [add_assoc,this]
      funext j; simp
    rw [back] at last
    have := e x s a
    rw [if_pos hx,← last] at this
    linear_combination (1/2:ℂ)*(-this)
  have all : ∀ k : ℕ, ∀ x s a, x i+k=cut i → v (x,s,a)=0 := by
    intro k
    induction k with
    | zero => intro x s a hx; exact z x s a (by simpa using hx)
    | succ k ih =>
      intro x s a hx
      rw [← e x s a,ih (x+unitStep i) s a (by simp only [Pi.add_apply,step_self]; push_cast at hx; rw [← hx]; ring),mul_zero]
  funext ⟨x,s,a⟩
  exact all (cut i-x i).val x s a (by simp)

lemma aeval_eigen {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (r : ℝ) (v : n → ℂ) (h : A *ᵥ v=r • v)
    (p : Polynomial ℝ) : Polynomial.aeval A p *ᵥ v=p.eval r • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Matrix.add_mulVec,hp,hq,add_smul]
  | monomial k a =>
    have : A^k *ᵥ v=r^k • v := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,← Matrix.mulVec_mulVec,h,Matrix.mulVec_smul,ih,smul_smul,pow_succ,mul_comm]
    rw [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,Matrix.smul_mulVec,this,
      smul_smul,Polynomial.eval_monomial]
/-- The functional calculus acts on an eigenvector by the value at the eigenvalue. -/
lemma cfc_eigen {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : IsSelfAdjoint A) (f : ℝ → ℝ) (r : ℝ)
    (v : n → ℂ) (h : A *ᵥ v=r • v) : cfc f A *ᵥ v=f r • v := by
  by_cases h0 : v=0
  · simp [h0]
  have hr : r ∈ spectrum ℝ A := by
    rw [spectrum.mem_iff]; intro u
    apply h0
    have z : (algebraMap ℝ (Matrix n n ℂ) r-A) *ᵥ v=0 := by
      rw [Matrix.sub_mulVec,h,Algebra.algebraMap_eq_smul_one,Matrix.smul_mulVec,Matrix.one_mulVec,sub_self]
    obtain ⟨B,hB⟩ := u.exists_left_inv
    rw [← Matrix.one_mulVec v,← hB,← Matrix.mulVec_mulVec,z,Matrix.mulVec_zero]
  let fin := A.finite_real_spectrum
  let p := Lagrange.interpolate fin.toFinset id f
  have e : cfc f A=Polynomial.aeval A p := by
    rw [← cfc_polynomial _ A hA]
    exact cfc_congr fun z hz => (Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (fin.mem_toFinset.mpr hz)).symm
  rw [e,aeval_eigen A r v h,show p.eval r=f r from Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (fin.mem_toFinset.mpr hr)]
lemma sign_mulVec {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : IsSelfAdjoint A) (r : ℝ) (hr : 0<r)
    (v : n → ℂ) (h : A *ᵥ (A *ᵥ v)=r^2 • v) : cfc Real.sign A *ᵥ v=r⁻¹ • (A *ᵥ v) := by
  have a := cfc_eigen A hA Real.sign r (r • v+A *ᵥ v) (by
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,h,smul_add,smul_smul,sq,add_comm])
  have b := cfc_eigen A hA Real.sign (-r) (r • v-A *ᵥ v) (by
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,h,smul_sub,smul_smul,neg_mul,neg_smul,neg_smul,← sq]; abel)
  rw [Real.sign_of_pos hr,one_smul] at a
  rw [Real.sign_of_neg (neg_neg_of_pos hr)] at b
  have c := congrArg₂ (· + ·) a b
  simp only [← Matrix.mulVec_add] at c
  have d : r • v+A *ᵥ v+(r • v-A *ᵥ v)=(2*r) • v := by module
  rw [d,Matrix.mulVec_smul] at c
  have c : (2*r) • (cfc Real.sign A *ᵥ v)=(2:ℝ) • (A *ᵥ v) := by rw [c]; module
  have : cfc Real.sign A *ᵥ v=(2*r)⁻¹ • ((2*r) • (cfc Real.sign A *ᵥ v)) := by rw [smul_smul,inv_mul_cancel₀ (by positivity),one_smul]
  rw [this,c,smul_smul]; congr 1; field_simp

lemma hop_unitary (U : GaugeField N) (i) : star (hopping cut U i)*hopping cut U i=1 ∧ hopping cut U i*star (hopping cut U i)=1 := by
  rw [← shift_is]; exact (YM.CF.Lat.frame adjointHom U cut).shiftU i

/-- The spin matrix of `∑ i s_i γ_i`. -/
noncomputable def slash (s : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ := ∑ i, (I*s i) • gamma i
lemma slash_sq (s) : slash s*slash s=(-(∑ i, s i^2) : ℝ) • 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [slash,gamma,Matrix.mul_apply,Fin.sum_univ_four,Matrix.sum_apply,Matrix.one_apply] <;> ring_nf <;> simp <;> ring
lemma slash_five (s) : gammaFive*slash s=-(slash s*gammaFive) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [slash,gamma,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.sum_apply]
end Paper
