import Paper.Free

/-! # The free overlap operator is invertible -/
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} (cut : Lattice N)

lemma sum_mulVec' {n κ : Type*} [Fintype n] (S : Finset κ) (A : κ → Matrix n n ℂ) (v : n → ℂ) :
    (∑ i ∈ S, A i) *ᵥ v=∑ i ∈ S, A i *ᵥ v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,Matrix.add_mulVec,ih]

lemma hop_star_commute (i j) : hopping cut (trivialField N) i*star (hopping cut (trivialField N) j)=
    star (hopping cut (trivialField N) j)*hopping cut (trivialField N) i := by
  obtain ⟨a,b⟩ := hop_unitary cut (trivialField N) j
  calc
    _ = star (hopping cut (trivialField N) j)*(hopping cut (trivialField N) j*hopping cut (trivialField N) i)*star (hopping cut (trivialField N) j) := by
      rw [← mul_assoc,a,one_mul]
    _ = _ := by rw [hop_commute,mul_assoc,mul_assoc,b,mul_one]
lemma hop_overlap (i) : hopping cut (trivialField N) i*overlap cut (trivialField N)=
    overlap cut (trivialField N)*hopping cut (trivialField N) i := by
  have w : hopping cut (trivialField N) i*wilson cut (trivialField N)=wilson cut (trivialField N)*hopping cut (trivialField N) i := by
    unfold wilson
    simp only [add_mul,mul_add,neg_mul,mul_neg,one_mul,mul_one,Finset.sum_mul,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc,← spin_hop,mul_assoc,mul_assoc]
    simp only [sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,add_mul,mul_add]
    rw [hop_star_commute,hop_commute cut i j]
  have h : hermitianWilson cut (trivialField N)*hopping cut (trivialField N) i=
      hopping cut (trivialField N) i*hermitianWilson cut (trivialField N) := by
    unfold hermitianWilson
    rw [mul_assoc,← w,← mul_assoc,spin_hop,mul_assoc]
  obtain ⟨p,hp⟩ := cfc_is_polynomial (hermitianWilson cut (trivialField N))
    (Matrix.isHermitian_iff_isSelfAdjoint.mp (step02 cut _ trivial_regular).1) Real.sign
  have a := intertwine_aeval h p
  unfold overlap
  rw [hp,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,one_mul,mul_one,← mul_assoc,← spin_hop,mul_assoc,mul_assoc,a]

section Eigen
variable (u : Component N → ℂ) (z : Fin 4 → ℂ) (hz : ∀ i, hopping cut (trivialField N) i *ᵥ u=z i • u)
include hz
lemma phase_unit (h0 : u≠0) (i) : star (z i)*z i=1 := by
  have e : star (hopping cut (trivialField N) i *ᵥ u) ⬝ᵥ (hopping cut (trivialField N) i *ᵥ u)=star u ⬝ᵥ u := by
    rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,← Matrix.star_eq_conjTranspose,
      (hop_unitary cut (trivialField N) i).1,Matrix.vecMul_one]
  rw [hz,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc] at e
  have : star u ⬝ᵥ u≠0 := fun q => h0 (dotProduct_star_self_eq_zero.mp q)
  exact mul_right_cancel₀ this (by rw [e,one_mul])
lemma star_eigen (h0 : u≠0) (i) : star (hopping cut (trivialField N) i) *ᵥ u=star (z i) • u := by
  have a : star (hopping cut (trivialField N) i) *ᵥ (hopping cut (trivialField N) i *ᵥ u)=u := by
    rw [Matrix.mulVec_mulVec,(hop_unitary cut (trivialField N) i).1,Matrix.one_mulVec]
  rw [hz,Matrix.mulVec_smul] at a
  conv_rhs => rw [← a,smul_smul,phase_unit cut u z hz h0 i,one_smul]
lemma wilson_eigen (h0 : u≠0) (A : Matrix (Fin 4) (Fin 4) ℂ) : wilson cut (trivialField N) *ᵥ (onSpin A *ᵥ u)=
    onSpin (((-1+∑ i, (1-(z i).re) : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)+slash fun i => (z i).im)*A) *ᵥ u := by
  have t : ∀ i, hopping cut (trivialField N) i *ᵥ (onSpin A *ᵥ u)=z i • (onSpin A *ᵥ u) := fun i => by
    rw [Matrix.mulVec_mulVec,← spin_hop,← Matrix.mulVec_mulVec,hz,Matrix.mulVec_smul]
  have t' : ∀ i, star (hopping cut (trivialField N) i) *ᵥ (onSpin A *ᵥ u)=star (z i) • (onSpin A *ᵥ u) := fun i => by
    rw [Matrix.mulVec_mulVec,← spin_hop_star,← Matrix.mulVec_mulVec,star_eigen cut u z hz h0,Matrix.mulVec_smul]
  have sm : ∀ (B : Matrix (Fin 4) (Fin 4) ℂ) (c : ℂ), onSpin (N:=N) (c • B)=c • onSpin B := fun B c => by
    ext p q; simp only [onSpin,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]; split_ifs <;> ring
  have ad : ∀ B C : Matrix (Fin 4) (Fin 4) ℂ, onSpin (N:=N) (B+C)=onSpin B+onSpin C := fun B C => by
    ext p q; simp only [onSpin,Matrix.of_apply,Matrix.add_apply]; split_ifs <;> ring
  have r : ∀ i, (1/2:ℝ) • (z i • (onSpin A *ᵥ u)+star (z i) • (onSpin A *ᵥ u))=((z i).re:ℂ) • (onSpin A *ᵥ u) := fun i => by
    rw [← add_smul,Complex.star_def,Complex.add_conj,← Complex.coe_smul,smul_smul]; congr 1; push_cast; ring
  have m : ∀ i, (1/2:ℝ) • (z i • (onSpin A *ᵥ u)-star (z i) • (onSpin A *ᵥ u))=(I*(z i).im) • (onSpin A *ᵥ u) := fun i => by
    rw [← sub_smul,Complex.star_def,Complex.sub_conj,← Complex.coe_smul,smul_smul]; congr 1; push_cast; ring
  have right : onSpin (N:=N) (((-1+∑ i, (1-(z i).re) : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)+slash fun i => (z i).im)*A)=
      ((-1+∑ i, (1-(z i).re) : ℝ):ℂ) • onSpin A+∑ i, (I*(z i).im) • (onSpin (gamma i)*onSpin A) := by
    rw [add_mul,ad,smul_mul_assoc,one_mul,← Complex.coe_smul,sm]
    congr 1
    simp only [slash,Fin.sum_univ_four,add_mul,ad,smul_mul_assoc,sm,spin_mul]
  rw [right]
  unfold wilson
  simp only [Matrix.add_mulVec,Matrix.neg_mulVec,Matrix.one_mulVec,sum_mulVec',Matrix.sub_mulVec,Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec _ (onSpin _) (_ • (_-_)),t,t',r,m,Matrix.mulVec_smul]
  simp only [← Matrix.mulVec_mulVec,Finset.sum_add_distrib,← add_assoc]
  congr 1
  push_cast
  rw [add_smul,neg_smul,one_smul,Finset.sum_smul]
  simp only [sub_smul,one_smul]

/-- `D` has no zero mode on a joint eigenvector of the translations. -/
lemma no_joint_mode (h0 : u≠0) (hD : overlap cut (trivialField N) *ᵥ u=0) : False := by
  set M : ℝ := -1+∑ i, (1-(z i).re) with hM
  set s : Fin 4 → ℝ := fun i => (z i).im with hs
  obtain ⟨sa,-,gap,-,-⟩ := step02 cut (trivialField N) trivial_regular
  have ww := wilson_eigen cut u z hz h0
  have w1 : wilson cut (trivialField N) *ᵥ u=onSpin (M • 1+slash s) *ᵥ u := by
    have := ww 1
    rwa [spin_one,Matrix.one_mulVec,mul_one] at this
  have hu : hermitianWilson cut (trivialField N) *ᵥ u=onSpin (gammaFive*(M • 1+slash s)) *ᵥ u := by
    unfold hermitianWilson; rw [← Matrix.mulVec_mulVec,w1,Matrix.mulVec_mulVec,spin_mul]
  have alg : gammaFive*((M • 1+slash s)*(gammaFive*(M • 1+slash s)))=(M^2+∑ i, s i^2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have f := slash_five s
    have g : gammaFive*(M • 1+slash s)*gammaFive=M • 1-slash s := by
      rw [mul_add,f,add_mul,mul_smul_comm,mul_one,smul_mul_assoc,five_sq,neg_mul,mul_assoc,five_sq,mul_one]; rfl
    rw [← mul_assoc,← mul_assoc,g,sub_mul,mul_add,mul_add,slash_sq,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul,mul_smul_comm,mul_one]
    module
  have h2 : hermitianWilson cut (trivialField N) *ᵥ (hermitianWilson cut (trivialField N) *ᵥ u)=(M^2+∑ i, s i^2) • u := by
    rw [hu]; unfold hermitianWilson
    rw [← Matrix.mulVec_mulVec,ww,Matrix.mulVec_mulVec,spin_mul,alg]
    have : onSpin (N:=N) ((M^2+∑ i, s i^2) • 1)=(M^2+∑ i, s i^2) • 1 := by
      rw [← spin_one]; ext p q; simp only [onSpin,Matrix.of_apply,Matrix.smul_apply]; split_ifs <;> simp [mul_assoc]
    rw [this,Matrix.smul_mulVec,Matrix.one_mulVec]
  have pos : 0<M^2+∑ i, s i^2 := by
    have q := gap.dotProduct_mulVec_nonneg u
    rw [Matrix.sub_mulVec,sq,← Matrix.mulVec_mulVec,h2,Matrix.smul_mulVec,Matrix.one_mulVec,← sub_smul,dotProduct_smul] at q
    have p : 0<star u ⬝ᵥ u := dotProduct_star_self_pos_iff.mpr h0
    rw [Complex.lt_def] at p
    rw [Complex.le_def] at q
    have q1 := q.1
    simp only [Complex.zero_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at q1 p
    nlinarith [p.1]
  set r := Real.sqrt (M^2+∑ i, s i^2) with hr
  have rpos : 0<r := Real.sqrt_pos.mpr pos
  have rsq : r^2=M^2+∑ i, s i^2 := Real.sq_sqrt pos.le
  have S := sign_mulVec (hermitianWilson cut (trivialField N)) (Matrix.isHermitian_iff_isSelfAdjoint.mp sa) r rpos u (by rw [h2,rsq])
  have eq : onSpin ((r+M) • 1+slash s) *ᵥ u=0 := by
    have e := hD
    unfold overlap at e
    rw [Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,S,hu,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
      spin_mul,← mul_assoc,five_sq,one_mul] at e
    have e := (smul_eq_zero.mp e).resolve_left (by norm_num)
    have k : onSpin (N:=N) ((r+M) • 1+slash s)=r • 1+onSpin (M • 1+slash s) := by
      rw [← spin_one]; ext p q; simp only [onSpin,Matrix.of_apply,Matrix.smul_apply,Matrix.add_apply]; split_ifs <;> simp <;> ring
    rw [k,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
    have := congrArg (r • ·) e
    simpa [smul_add,smul_smul,mul_inv_cancel₀ rpos.ne'] using this
  have fin : (((r+M)^2+∑ i, s i^2) : ℝ) • u=0 := by
    have := congrArg (onSpin ((r+M) • 1-slash s) *ᵥ ·) eq
    simp only [Matrix.mulVec_zero,Matrix.mulVec_mulVec,spin_mul] at this
    have k : ((r+M) • 1-slash s)*((r+M) • 1+slash s)=((r+M)^2+∑ i, s i^2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [sub_mul,mul_add,mul_add,slash_sq,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul,mul_smul_comm,mul_one]; module
    rw [k] at this
    have l : onSpin (N:=N) (((r+M)^2+∑ i, s i^2) • 1)=((r+M)^2+∑ i, s i^2) • 1 := by
      rw [← spin_one]; ext p q; simp only [onSpin,Matrix.of_apply,Matrix.smul_apply]; split_ifs <;> simp [mul_assoc]
    rwa [l,Matrix.smul_mulVec,Matrix.one_mulVec] at this
  have zero := (smul_eq_zero.mp fin).resolve_right h0
  have nn : 0 ≤ ∑ i, s i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have ss : ∑ i, s i^2=0 := by nlinarith [sq_nonneg (r+M)]
  have rm : r+M=0 := by have : (r+M)^2=0 := by nlinarith [sq_nonneg (r+M)]
                        exact pow_eq_zero_iff two_ne_zero |>.mp this
  have im : ∀ i, (z i).im=0 := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (s i)).mp ss i (Finset.mem_univ i)
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have re : ∀ i, (z i).re=1 ∨ (z i).re=-1 := fun i => by
    have := congrArg Complex.re (phase_unit cut u z hz h0 i)
    simp [im i] at this
    exact mul_self_eq_one_iff.mp this
  have one : ∀ i, 0 ≤ 1-(z i).re := fun i => by rcases re i with h | h <;> rw [h] <;> norm_num
  have : (z 0).re=1 := by
    rcases re 0 with h | h
    · exact h
    exfalso
    have : 1-(z 0).re ≤ ∑ i, (1-(z i).re) := Finset.single_le_sum (f:=fun i => 1-(z i).re) (fun i _ => one i) (Finset.mem_univ 0)
    rw [h] at this; linarith
  have : z 0=1 := Complex.ext this (im 0)
  exact h0 (no_constant cut 0 u (by rw [hz,this,one_smul]))
end Eigen

/-- The free overlap operator is injective. -/
theorem free_kernel (v : Component N → ℂ) (h : overlap cut (trivialField N) *ᵥ v=0) : v=0 := by
  by_contra h0
  let T : Fin 4 → Module.End ℂ (Component N → ℂ) := fun i => Matrix.mulVecLin (hopping cut (trivialField N) i)
  let W := LinearMap.ker (Matrix.mulVecLin (overlap cut (trivialField N)))
  obtain ⟨u,hu,u0,z,hz⟩ := common_eigenvector 4 T W ((Submodule.ne_bot_iff _).mpr ⟨v,h,h0⟩)
    (fun i j => LinearMap.ext fun x => by
      change _ *ᵥ (_ *ᵥ x)=_ *ᵥ (_ *ᵥ x); rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hop_commute])
    (fun i x hx => by
      change _ *ᵥ (_ *ᵥ x)=0
      have hx : overlap cut (trivialField N) *ᵥ x=0 := hx
      rw [Matrix.mulVec_mulVec,← hop_overlap,← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero])
  exact no_joint_mode cut u z hz u0 hu
theorem free_det : (overlap cut (trivialField N)).det≠0 := by
  intro h
  obtain ⟨v,h0,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  exact h0 (free_kernel cut v hv)
end Paper
