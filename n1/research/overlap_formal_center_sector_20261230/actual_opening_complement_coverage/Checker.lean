import Response

/-! A two-sublattice Wilson block and the stability of its low modes.
The grading below is sublattice parity. It is independent of spin chirality.
No commutation between different lattice directions is required. -/
set_option autoImplicit false
set_option maxRecDepth 7000
noncomputable section
open YM.CF Actual1655.Spectral Opening1655 Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Complement1655

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The folded zero-phase hypotheses on the four actual shifts. -/
structure Checker (W : WilsonFrame I) (Z : UNI I) : Prop where
  adj (i : Fin 4) : IsSelfAdjoint (W.T i)
  odd (i : Fin 4) : Z.val * W.T i = -(W.T i * Z.val)
  close (i j : Fin 4) : ‖W.T i - W.T j‖ ≤ 1/3

variable {W : WilsonFrame I} {Z : UNI I}

def hopping (W : WilsonFrame I) := ∑ i, W.T i

theorem checker_square (h : Checker W Z) (i : Fin 4) : W.T i * W.T i = 1 := by
  have e : star (W.T i) * W.T i = 1 := (W.shiftU i).1
  rwa [(h.adj i).star_eq] at e

theorem checker_inc (h : Checker W Z) (i : Fin 4) : W.inc i = 1 - W.T i := by
  rw [WilsonFrame.inc,WilsonFrame.diff,WilsonFrame.lap,(h.adj i).star_eq,
    sub_self,smul_zero,mul_zero,add_zero,← two_smul ℝ,smul_smul]
  norm_num

theorem checker_wilson (h : Checker W Z) :
    W.H0 = (3:ℝ) • (1 : Op I) - hopping W := by
  rw [WilsonFrame.H0,hopping]
  simp only [(checker_inc h),Fin.sum_univ_four]
  module

theorem checker_self (h : Checker W Z) : IsSelfAdjoint W.H0 := by
  rw [isSelfAdjoint_iff,(checker_wilson h),hopping,star_sub,star_smul,star_trivial,
    star_one,star_sum]
  simp only [fun i => (h.adj i).star_eq]

theorem checker_reflect (h : Checker W Z) :
    twist Z W.H0 = (6:ℝ) • (1 : Op I) - W.H0 := by
  have e : Z.val * hopping W = -(hopping W * Z.val) := by
    simp only [hopping,Matrix.mul_sum,Matrix.sum_mul,h.odd,Finset.sum_neg_distrib]
  rw [(checker_wilson h),twist_formula,mul_sub,Algebra.mul_smul_comm,mul_one,e,sub_mul,
    Algebra.smul_mul_assoc,Z.property.2,neg_mul,mul_assoc,Z.property.2,mul_one]
  module

theorem checker_square_eq (h : Checker W Z) : W.H^2 = W.H0^2 := by
  rw [sq,W.H_square,(checker_self h).star_eq,sq]

/-- The donor series has exactly the same even part for H and H0. -/
theorem checker_collapse (h : Checker W Z) : W.overlap = projector W.H0 := by
  have e : rsEval W.H = rsEval W.H0 := by
    simp only [rsEval,rsTerm,slack,(checker_square_eq h)]
  rw [WilsonFrame.overlap,projector,polarity,polarity,e,← mul_assoc,
    Algebra.mul_smul_comm,WilsonFrame.H,← mul_assoc,W.chirSq,one_mul]

variable [Nonempty I]

/-- A pair estimate from the square of the difference of two involutions. -/
theorem checker_pair (h : Checker W Z) (i j : Fin 4) :
    (15/8:ℝ) • (1 : Op I) ≤ W.T i * W.T j + W.T j * W.T i := by
  have b : ‖(W.T i - W.T j)^2‖ ≤ 1/8 := by
    refine (norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) (h.close i j) 2).trans ?_)
    norm_num
  have le : (W.T i - W.T j)^2 ≤ (1/8:ℝ) • (1 : Op I) :=
    (op_le_norm_one (((h.adj i).sub (h.adj j)).pow _)).trans
      (smul_le_smul_of_nonneg_right b zero_le_one)
  calc
    _ = (1:Op I) + 1 - (1/8:ℝ) • (1 : Op I) := by module
    _ ≤ (1:Op I) + 1 - (W.T i - W.T j)^2 := sub_le_sub_left le _
    _ = _ := by rw [sq,sub_mul,mul_sub,mul_sub,(checker_square h),(checker_square h)]; abel

theorem checker_hopping_gap (h : Checker W Z) :
    (15:ℝ) • (1 : Op I) ≤ (hopping W)^2 := by
  have x := sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ =>
    sum_le_sum (s := (univ : Finset (Fin 4))) fun j _ => (checker_pair h) i j)
  simp only [sum_add_distrib,← Matrix.mul_sum,← Matrix.sum_mul] at x
  have y := smul_le_smul_of_nonneg_left x (by norm_num : (0:ℝ) ≤ 1/2)
  simp only [Fin.sum_univ_four] at y
  rw [hopping,Fin.sum_univ_four,sq]
  convert! y using 1 <;> module


/-- The ends of the gap are separated without assuming diagonalizable
translations in a common basis. -/
theorem checker_bands (h : Checker W Z) (V : UNI I) (d : I → ℝ)
    (diag : W.H0 = spectral V d) (i : I) :
    d i ≤ -(3/4) ∨ 27/4 ≤ d i := by
  have a : hopping W = (3:ℝ) • (1 : Op I) - W.H0 := by rw [(checker_wilson h),sub_sub_cancel]
  have g := (checker_hopping_gap h)
  rw [a,diag,← spectral_one V,spectral_smul,spectral_smul,spectral_sub,
    spectral_pow,spectral_le] at g
  have x : (15:ℝ) ≤ (3 - d i)^2 := by simpa using g i
  by_contra! y
  nlinarith [mul_pos (sub_pos.mpr y.1) (sub_pos.mpr y.2)]

theorem checker_safe0 (h : Checker W Z) : Safe W.H0 := by
  refine ⟨(checker_self h), ?_, ?_⟩
  · have e : W.H0 = W.chir * W.H := by
      rw [WilsonFrame.H,← mul_assoc,W.chirSq,one_mul]
    rw [e]
    refine (norm_mul_le _ _).trans ?_
    rw [W.chir_norm,one_mul]
    exact W.bounded.trans (by norm_num)
  · obtain ⟨V,d,diag⟩ := spectral_exists _ (checker_self h)
    rw [diag,← spectral_one V,spectral_smul,spectral_pow,spectral_le]
    intro i
    have x : (1/2:ℝ) ≤ d i^2 := by rcases (checker_bands h) V d diag i with b | b <;> nlinarith
    simpa using x

theorem checker_safe (h : Checker W Z) : Safe W.H :=
  ⟨W.selfadjoint,W.bounded.trans (by norm_num),by rw [(checker_square_eq h)]; exact (checker_safe0 h).margin⟩

theorem checker_projection (h : Checker W Z) : IsStarProjection W.overlap := by
  rw [(checker_collapse h)]
  exact (checker_safe0 h).projection

omit [Nonempty I] in
theorem rotate_spectral (Z V : UNI I) (d : I → ℝ) :
    twist Z (spectral V d) = spectral (Z*V) d := by
  unfold spectral
  rw [twist_formula,twist_formula,twist_formula]
  change _ = (Z.val * V.val) * _ * star (Z.val * V.val)
  rw [star_mul]
  simp only [mul_assoc]

omit [Nonempty I] in
theorem rotate_safe (Z : UNI I) (A : Op I) (s : Safe A) : Safe (twist Z A) := by
  refine ⟨?_,by rw [twist_norm]; exact s.bound,?_⟩
  · rw [isSelfAdjoint_iff,← map_star,s.self.star_eq]
  · have g := twist_mono Z s.margin
    rwa [map_pow,map_smul,map_one] at g

theorem rotate_projector (Z : UNI I) (A : Op I) (s : Safe A) :
    twist Z (projector A) = projector (twist Z A) := by
  obtain ⟨V,d,rfl⟩ := spectral_exists A s.self
  have g := rotate_safe Z _ s
  rw [rotate_spectral] at g
  rw [projector_spectral V d s,rotate_spectral,rotate_spectral,projector_spectral _ _ g]

/-- Sublattice parity interchanges the exact zero and unit sectors. -/
theorem checker_flip (h : Checker W Z) : twist Z W.overlap = 1 - W.overlap := by
  obtain ⟨V,d,diag⟩ := spectral_exists _ (checker_self h)
  have s := (checker_safe0 h)
  have t := rotate_safe Z _ (checker_safe0 h)
  rw [diag] at s
  rw [(checker_reflect h),diag,← spectral_one V,spectral_smul,spectral_sub] at t
  rw [(checker_collapse h),rotate_projector Z _ (checker_safe0 h),(checker_reflect h),diag,← spectral_one V,
    spectral_smul,spectral_sub,projector_spectral _ _ t,projector_spectral _ _ s,spectral_sub]
  refine congrArg (spectral V) ?_
  funext i
  simp only [occ,Pi.sub_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,mul_one]
  rcases (checker_bands h) V d diag i with b | b
  · rw [if_pos (by linarith),if_neg (by linarith),sub_zero]
  · rw [if_neg (by linarith),if_pos (by linarith),sub_self]

/-- Number of complex slots killed by a matrix. -/
def nullity (A : Op I) := Module.finrank ℂ (LinearMap.ker A.mulVecLin)

omit [Nonempty I] in
theorem complement_rank (A : Op I) (ha : A * A = A) :
    nullity A = (1 - A).rank := by
  have hr : LinearMap.ker A.mulVecLin = LinearMap.range (1-A).mulVecLin := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_range,Matrix.mulVecLin_apply]
    constructor
    · intro hx
      exact ⟨x,by rw [Matrix.mulVecLin_apply,Matrix.sub_mulVec,Matrix.one_mulVec,hx,sub_zero]⟩
    · rintro ⟨v,rfl⟩
      rw [Matrix.mulVecLin_apply,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_sub,
        Matrix.mulVec_mulVec,ha,sub_self]
  rw [nullity,hr,← Matrix.rank]

omit [Nonempty I] in
theorem rotate_rank (Z : UNI I) (A : Op I) : (twist Z A).rank = A.rank := by
  have u : IsUnit Z.val.det := (Matrix.isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe
  have v : IsUnit (star Z.val).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (Unitary.isUnit_coe (U:=star Z))
  rw [twist_formula,Matrix.rank_mul_eq_left_of_isUnit_det _ _ v,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ u]

/-- In complex dimensions the two spaces have equal size. -/
theorem checker_half (h : Checker W Z) :
    2 * nullity W.overlap = Fintype.card I ∧
    2 * nullity (1-W.overlap) = Fintype.card I := by
  have eq := rotate_rank Z W.overlap
  rw [(checker_flip h)] at eq
  have x := LinearMap.finrank_range_add_finrank_ker W.overlap.mulVecLin
  have y := LinearMap.finrank_range_add_finrank_ker (1-W.overlap).mulVecLin
  rw [← Matrix.rank,Module.finrank_pi] at x y
  have p := complement_rank _ (checker_projection h).isIdempotentElem.eq
  unfold nullity at *
  omega

theorem checker_folded (h : Checker W Z) (size : Fintype.card I = 24) :
    IsStarProjection W.overlap ∧ nullity W.overlap = 12 ∧ nullity (1-W.overlap) = 12 := by
  have t := (checker_half h)
  exact ⟨(checker_projection h),by omega,by omega⟩

omit [Nonempty I] in
theorem moved_rank (A B : Op I) (r : ℝ) (small : hs (B-A) ≤ r)
    (V : UNI I) (z : I → ℂ) (diag : B = V.val * Matrix.diagonal z * star V.val) :
    nullity A ≤ (univ.filter fun i => q (z i) ≤ r).card := by
  apply trial_rank B V z diag
  intro v hv
  have eq : A *ᵥ v = 0 := hv
  have b := hs_energy (B-A) v
  rw [Matrix.sub_mulVec,eq,sub_zero] at b
  exact b.trans (mul_le_mul_of_nonneg_right small
    (sum_nonneg fun _ _ => Complex.normSq_nonneg _))

/- The complementary trial on the excited slots has the same cost. -/
omit [Nonempty I] in
theorem moved_high (A B : Op I) (r : ℝ) (small : hs (B-A) ≤ r)
    (V : UNI I) (z : I → ℂ) (diag : B = V.val * Matrix.diagonal z * star V.val)
    (circle : ∀ i, (z i).re = Complex.normSq (z i)) :
    nullity (1-A) ≤ (univ.filter fun i => 1-r ≤ q (z i)).card := by
  have d : B-1 = V.val * Matrix.diagonal (fun i => z i - 1) * star V.val := by
    rw [diag,← Matrix.diagonal_sub z (fun _ => (1:ℂ)),Matrix.diagonal_one,
      mul_sub,mul_one,sub_mul,V.property.2]
  have eq : nullity (1-A) = nullity (A-1) := by
    have k : LinearMap.ker (1-A).mulVecLin = LinearMap.ker (A-1).mulVecLin := by
      ext v
      rw [LinearMap.mem_ker,LinearMap.mem_ker,Matrix.mulVecLin_apply,
        Matrix.mulVecLin_apply,Matrix.sub_mulVec,Matrix.sub_mulVec,sub_eq_zero,sub_eq_zero]
      exact eq_comm
    rw [nullity,nullity,k]
  rw [eq]
  have bound : hs ((B-1) - (A-1)) ≤ r := by rwa [sub_sub_sub_cancel_right]
  refine (moved_rank _ _ _ bound V _ d).trans (card_le_card ?_)
  intro i hi
  rw [mem_filter] at hi ⊢
  have iden : q (z i - 1) = 1 - q (z i) := by
    have he := circle i
    simp only [q,Complex.normSq_apply,Complex.sub_re,Complex.one_re,
      Complex.sub_im,Complex.one_im] at he ⊢
    nlinarith
  exact ⟨hi.1,by linarith [hi.2]⟩


omit [Nonempty I] in
theorem two_bands (z : I → ℂ) (r : ℝ) (small : r < 1/2)
    (u v : ℕ) (sz : 2*u = Fintype.card I ∧ 2*v = Fintype.card I)
    (x : u ≤ (univ.filter fun i => q (z i) ≤ r).card)
    (y : v ≤ (univ.filter fun i => 1-r ≤ q (z i)).card) :
    2 * (univ.filter fun i => q (z i) ≤ r).card = Fintype.card I ∧
    2 * (univ.filter fun i => 1-r ≤ q (z i)).card = Fintype.card I ∧
    ∀ i, q (z i) ≤ r ∨ 1-r ≤ q (z i) := by
  let lo := univ.filter fun i => q (z i) ≤ r
  let hi := univ.filter fun i => 1-r ≤ q (z i)
  have ds : Disjoint lo hi := by
    refine disjoint_left.mpr fun i a b => ?_
    linarith only [small,(mem_filter.mp a).2,(mem_filter.mp b).2]
  have cu := card_union_of_disjoint ds
  have cv := card_le_univ (lo ∪ hi)
  change u ≤ lo.card at x
  change v ≤ hi.card at y
  change 2 * lo.card = _ ∧ 2 * hi.card = _ ∧ _
  have all : lo ∪ hi = univ := eq_univ_of_card _ (by omega)
  refine ⟨by omega,by omega,fun i => ?_⟩
  have u : i ∈ lo ∪ hi := by rw [all]; exact mem_univ i
  simpa [lo,hi] using u

omit [Nonempty I] in
theorem diagonal_circle (D : Op I) (V : UNI I) (z : I → ℂ)
    (diag : D = V.val * Matrix.diagonal z * star V.val)
    (gw : D + star D = D * star D + D * star D) (i : I) :
    (z i).re = Complex.normSq (z i) := by
  have t : twist V (Matrix.diagonal z) = D := by rw [twist_formula,diag]
  let A := Matrix.diagonal z
  have m : A + star A = A * star A + A * star A := by
    apply (twist V).injective
    change twist V (A + star A) = twist V (A * star A + A * star A)
    simp only [A,map_add,map_mul,map_star,t]
    exact gw
  have e := congrArg (fun X : Op I => (X i i).re) m
  simp only [A,Matrix.add_apply,Matrix.diagonal_mul,Matrix.star_apply,
    Matrix.diagonal_apply_eq,Complex.star_def,Complex.mul_conj,Complex.add_re,
    Complex.conj_re,Complex.ofReal_re] at e
  linarith

/-- Two separated closed bands, including all ties. -/
theorem checker_response_bands (h : Checker W Z) (B : WilsonFrame I)
    (chir : B.chir = W.chir) (safe : Safe B.H) (r : ℝ)
    (bound : hs (B.H - W.H) ≤ 2*r) (small : r < 1/2)
    (V : UNI I) (z : I → ℂ)
    (diag : B.overlap = V.val * Matrix.diagonal z * star V.val) :
    2 * (univ.filter fun i => q (z i) ≤ r).card = Fintype.card I ∧
    2 * (univ.filter fun i => 1-r ≤ q (z i)).card = Fintype.card I ∧
    ∀ i, q (z i) ≤ r ∨ 1-r ≤ q (z i) := by
  have le := (frame_hs W B chir (checker_safe h) safe).trans bound
  have m : hs (B.overlap - W.overlap) ≤ r :=
    le_of_mul_le_mul_left le (by norm_num)
  have x := moved_rank _ _ _ m V z diag
  have y := moved_high _ _ _ m V z diag (diagonal_circle B.overlap V z diag (gw_circle B safe))
  have sz := (checker_half h)
  exact two_bands z r small _ _ sz x y

omit [Nonempty I] [DecidableEq I] in
theorem energy_sq (x : I → ℂ) :
    energy x = ‖(EuclideanSpace.equiv I ℂ).symm x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [energy,q,Complex.sq_norm]
  rfl

omit [Nonempty I] in
theorem hs_op (A : Op I) : hs A ≤ Fintype.card I * ‖A‖^2 := by
  calc
    _ ≤ ∑ _j : I, ‖A‖^2 := by
      refine sum_le_sum fun j _ => ?_
      rw [energy_sq,← Matrix.mulVec_single_one]
      have t := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (Pi.single j (1:ℂ)))
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using t) _
    _ = _ := by simp

theorem increment_bound (A B : WilsonFrame I) (same : B.gamma = A.gamma) (i : Fin 4) :
    ‖B.inc i - A.inc i‖ ≤ 2 * ‖B.T i - A.T i‖ := by
  let X := B.T i - A.T i
  have diff : B.inc i - A.inc i =
      -((1/2:ℝ) • (X + star X)) + A.gamma i * ((1/2:ℝ) • (X - star X)) := by
    simp only [WilsonFrame.inc,WilsonFrame.lap,WilsonFrame.diff,same,X,star_sub,
      Algebra.mul_smul_comm,mul_sub]
    module
  have p : ‖(1/2:ℝ) • (X + star X)‖ ≤ ‖X‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le X (star X),norm_star X]
  have n : ‖(1/2:ℝ) • (X - star X)‖ ≤ ‖X‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith [norm_sub_le X (star X),norm_star X]
  rw [diff, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_mul_le _ _).trans ?_))
  · rw [norm_neg]; exact p
  · rw [A.gamma_norm,one_mul]; exact n

theorem wilson_bound (A B : WilsonFrame I) (same : B.gamma = A.gamma)
    (chir : B.chir = A.chir) (δ : ℝ) (step : ∀ i, ‖B.T i - A.T i‖ ≤ δ) :
    ‖B.H - A.H‖ ≤ 8*δ := by
  rw [WilsonFrame.H,WilsonFrame.H,chir,← mul_sub]
  refine (norm_mul_le _ _).trans ?_
  rw [A.chir_norm,one_mul,WilsonFrame.H0,WilsonFrame.H0,add_sub_add_left_eq_sub,
    ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => 2*δ) (fun i _ =>
    (increment_bound A B same i).trans
      (mul_le_mul_of_nonneg_left (step i) (by norm_num)))).trans ?_
  rw [Fin.sum_univ_four]
  linarith


/-- In a 24-dimensional block, changing each represented shift by at most
δ confines every squared height to one of two bands of width 768δ². -/
theorem checker_detuned (h : Checker W Z) (size : Fintype.card I = 24)
    (B : WilsonFrame I) (same : B.gamma = W.gamma) (chir : B.chir = W.chir)
    (safe : Safe B.H) (δ : ℝ) (step : ∀ i, ‖B.T i - W.T i‖ ≤ δ)
    (small : 768 * δ^2 < 1/2) :
    ∃ (V : UNI I) (z : I → ℂ),
      B.overlap = V.val * Matrix.diagonal z * star V.val ∧
      (univ.filter fun i => q (z i) ≤ 768 * δ^2).card = 12 ∧
      (univ.filter fun i => 1 - 768 * δ^2 ≤ q (z i)).card = 12 ∧
      ∀ i, q (z i) ≤ 768 * δ^2 ∨ 1 - 768 * δ^2 ≤ q (z i) := by
  obtain ⟨V,z,diag⟩ := normal_diag _ (frame_normal B safe)
  have b : hs (B.H - W.H) ≤ 2 * (768 * δ^2) := by
    refine (hs_op _).trans ?_
    rw [size]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (wilson_bound W B same chir δ step) 2) (Nat.cast_nonneg _)).trans ?_
    push_cast
    exact le_of_eq (by ring)
  obtain ⟨x,y,t⟩ := (checker_response_bands h) B chir safe _ b small V z diag
  exact ⟨V,z,diag,by omega,by omega,t⟩

/-- A sufficient radius that also supplies the donor sign margin for B. -/
theorem checker_detuned_safe (h : Checker W Z) (B : WilsonFrame I)
    (same : B.gamma = W.gamma) (chir : B.chir = W.chir)
    (δ : ℝ) (step : ∀ i, ‖B.T i - W.T i‖ ≤ δ) (small : δ ≤ 1/3328) :
    Safe B.H := by
  have g : (9/16:ℝ) • (1 : Op I) ≤ W.H^2 := by
    obtain ⟨V,d,diag⟩ := spectral_exists _ (checker_self h)
    rw [(checker_square_eq h),diag,← spectral_one V,spectral_smul,spectral_pow,spectral_le]
    intro i
    have x : (9/16:ℝ) ≤ d i^2 := by rcases (checker_bands h) V d diag i with b | b <;> nlinarith
    simpa using x
  have n : ‖W.H - B.H‖ ≤ 1/416 := by
    rw [norm_sub_rev]
    exact (wilson_bound W B same chir δ step).trans (by linarith)
  have b : ‖W.H^2 - B.H^2‖ ≤ 1/16 := by
    rw [show W.H^2 - B.H^2 = W.H * (W.H - B.H) + (W.H - B.H) * B.H by
      rw [sq,sq,mul_sub,sub_mul]; abel]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul W.bounded n (norm_nonneg _) (by norm_num)))
      ((norm_mul_le _ _).trans (mul_le_mul n B.bounded (norm_nonneg _) (by norm_num)))).trans ?_)
    norm_num
  have t := (op_le_norm_one ((W.selfadjoint.pow 2).sub (B.selfadjoint.pow 2))).trans
    (smul_le_smul_of_nonneg_right b zero_le_one)
  refine ⟨B.selfadjoint,B.bounded.trans (by norm_num),?_⟩
  calc
    _ = (9/16:ℝ) • (1 : Op I) - (1/16:ℝ) • (1 : Op I) := by module
    _ ≤ W.H^2 - (W.H^2 - B.H^2) := sub_le_sub g t
    _ = _ := by rw [sub_sub_cancel]

section Block
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Sublattice parity on two copies of the spin-color fiber. -/
def parity (J : Type) [Fintype J] [DecidableEq J] : UNI (J ⊕ J) :=
  ⟨Matrix.fromBlocks (1:Op J) 0 0 (-1:Op J),by
    constructor <;>
      simp [Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply]⟩

/-- Off-diagonal adjoint blocks can be different in all four directions. -/
theorem folded_shifts (B : WilsonFrame (J ⊕ J)) (R : Fin 4 → Op J)
    (block : ∀ i, B.T i = Matrix.fromBlocks 0 (R i) (star (R i)) 0)
    (close : ∀ i j, ‖B.T i - B.T j‖ ≤ 1/3) : Checker B (parity J) := by
  refine ⟨fun i => ?_,fun i => ?_,close⟩
  · rw [isSelfAdjoint_iff,block]
    simp [Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose]
  · rw [block]
    simp [parity,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg]

end Block

end Complement1655
