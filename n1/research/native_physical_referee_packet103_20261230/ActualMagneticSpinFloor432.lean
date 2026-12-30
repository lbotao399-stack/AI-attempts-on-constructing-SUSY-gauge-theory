import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
noncomputable section
open scoped Matrix BigOperators
namespace ActualMagneticSpinFloor432
abbrev SpinMat := Matrix (Fin 4) (Fin 4) ℂ
-- Literal native gammaSpin and gradingSpin from ActualFiniteSU2OverlapU01.
def gammaSpin : Fin 4 → SpinMat :=
  ![!![0,0,0,-Complex.I;0,0,-Complex.I,0;0,Complex.I,0,0;Complex.I,0,0,0],
    !![0,0,0,-1;0,0,1,0;0,1,0,0;-1,0,0,0],
    !![0,0,-Complex.I,0;0,0,0,Complex.I;Complex.I,0,0,0;0,-Complex.I,0,0],
    !![0,0,1,0;0,0,0,1;1,0,0,0;0,1,0,0]]
def gradingSpin : SpinMat :=
  !![1,0,0,0;0,1,0,0;0,0,-1,0;0,0,0,-1]
def vSq (v : Fin 4→ℝ) : ℝ := ∑ μ, (v μ)^2
def slashV (v : Fin 4→ℝ) : SpinMat := ∑ μ, (v μ:ℂ) • gammaSpin μ
def bandK (v : Fin 4→ℝ) : SpinMat := gradingSpin*slashV v
def freeSpinW (v : Fin 4→ℝ) : SpinMat :=
  ((1+vSq v:ℝ):ℂ)⁻¹ •
    (((1-vSq v:ℝ):ℂ) • gradingSpin + (2*Complex.I:ℂ) • bandK v)
def proj (v : Fin 4→ℝ) : SpinMat := (1/2:ℂ) • (1+freeSpinW v)
def plus : SpinMat := (1/2:ℂ) • (1+gradingSpin)

theorem vSq_nonneg (v : Fin 4→ℝ) : 0≤vSq v :=
  Finset.sum_nonneg (fun _ _=>sq_nonneg _)
theorem grading_sq : gradingSpin*gradingSpin=1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [gradingSpin,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      Matrix.cons_val_succ,Matrix.cons_val_zero] <;> norm_num
theorem grading_gamma (i:Fin 4) : gradingSpin*gammaSpin i=-(gammaSpin i*gradingSpin) := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [gradingSpin,gammaSpin,Matrix.mul_apply,Fin.sum_univ_four] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      Matrix.cons_val_succ,Matrix.cons_val_zero] <;> norm_num
theorem slash_anti (v : Fin 4→ℝ) : gradingSpin*slashV v=-(slashV v*gradingSpin) := by
  unfold slashV
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  rw [grading_gamma,smul_neg]
theorem bandK_anti (v : Fin 4→ℝ) : gradingSpin*bandK v+bandK v*gradingSpin=0 := by
  unfold bandK
  rw [← Matrix.mul_assoc,grading_sq,Matrix.one_mul,Matrix.mul_assoc,show
    slashV v*gradingSpin=-(gradingSpin*slashV v) by rw [slash_anti]; simp]
  rw [Matrix.mul_neg,← Matrix.mul_assoc,grading_sq,Matrix.one_mul,add_neg_cancel]

/-- Actual primary Bands symbol anticommutator.  B7 original
freeSpin_involution supplies W²=1 separately. -/
theorem freeSpin_anticomm (v : Fin 4→ℝ) :
    freeSpinW v*gradingSpin+gradingSpin*freeSpinW v =
       (((2*(1-vSq v)/(1+vSq v):ℝ):ℂ)) • (1:SpinMat) := by
  have hn : ((1+vSq v:ℝ):ℂ)≠0 := by
    exact_mod_cast (by linarith [vSq_nonneg v] : (0:ℝ)<1+vSq v).ne'
  have hi : bandK v*gradingSpin=-(gradingSpin*bandK v) := by
    have h := bandK_anti v
    rw [add_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  unfold freeSpinW
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,grading_sq,hi,smul_neg]
  push_cast
  match_scalars
  all_goals field_simp
  all_goals ring

/-- Exact same actual spin projection compressed through plus. The
only extra input is B7's literal independent involution theorem
for this precise original W, not a postulated projection metric. -/
theorem spin_projection_plus_gram (v : Fin 4→ℝ)
    (hW : freeSpinW v*freeSpinW v=1) :
    proj v*plus*proj v = (((1+vSq v:ℝ):ℂ)⁻¹) • proj v := by
  let W := freeSpinW v
  let G := gradingSpin
  let a : ℂ := ((1-vSq v)/(1+vSq v):ℝ)
  have ha : W*G+G*W = (2*a) • (1:SpinMat) := by
    dsimp [W,G,a]
    rw [freeSpin_anticomm]
    push_cast
    congr 1
    ring
  have hWG : W*G = (2*a) • (1:SpinMat)-G*W := by
    rw [←ha]
    abel
  have hWGW : W*G*W = (2*a) • W-G := by
    rw [hWG, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [show W*W=1 from hW,Matrix.mul_one]
  have hsum : (1+W)*(1+G)*(1+W) =
      (2+2*a) • (1+W) := by
    calc
      _ = 1+W+G+G*W+W+W*W+W*G+W*G*W := by noncomm_ring
      _ = (2+2*a) • (1+W) := by
        rw [show W*W=1 from hW,hWGW,hWG]
        simp only [smul_add,add_smul]
        module
  have hn : ((1+vSq v:ℝ):ℂ)≠0 := by
    exact_mod_cast (by linarith [vSq_nonneg v] : (0:ℝ)<1+vSq v).ne'
  change ((1/2:ℂ) • (1+W))*((1/2:ℂ) • (1+G))*((1/2:ℂ) • (1+W)) =
     (((1+vSq v:ℝ):ℂ)⁻¹) • ((1/2:ℂ) • (1+W))
  rw [smul_mul_smul_comm,smul_mul_smul_comm,hsum,smul_smul,smul_smul]
  congr 1
  dsimp [a]
  push_cast
  push_cast at hn
  field_simp [hn]
  ring

/-- Original grading and plus projection are exactly Hermitian. -/
theorem grading_hermitian : gradingSpinᴴ=gradingSpin := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [gradingSpin]
theorem plus_hermitian : plusᴴ=plus := by
  unfold plus
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,
    Matrix.conjTranspose_one,grading_hermitian]
  norm_num
theorem plus_sq : plus*plus=plus := by
  unfold plus
  rw [smul_mul_smul_comm]
  have he : ((1:SpinMat)+gradingSpin)*(1+gradingSpin)=(2:ℂ) • ((1:SpinMat)+gradingSpin) := by
    simp [Matrix.add_mul,Matrix.mul_add,grading_sq,two_smul]
    abel
  rw [he,smul_smul]
  norm_num

/-- Actual spin range Gram.  Both hW/hWH are supplied by B7's
independently native-proved original free symbol involution/reality. -/
theorem spin_range_norm_sq (v : Fin 4→ℝ)
    (hW : freeSpinW v*freeSpinW v=1)
    (hWH : (freeSpinW v)ᴴ=freeSpinW v)
    (u : EuclideanSpace ℂ (Fin 4))
    (hu : (proj v).mulVec (⇑u : Fin 4→ℂ) = (⇑u : Fin 4→ℂ)) :
    ‖Matrix.toEuclideanLin plus u‖^2 = ((1+vSq v)⁻¹)*‖u‖^2 := by
  have hP : (proj v)ᴴ=proj v := by
    unfold proj
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,
      Matrix.conjTranspose_one,hWH]
    norm_num
  have hvec : (star (⇑u : Fin 4→ℂ)) ᵥ* (proj v) = star (⇑u : Fin 4→ℂ) := by
    rw [← hP,Matrix.vecMul_conjTranspose,star_star,hu]
  have h1 : dotProduct (star (⇑u : Fin 4→ℂ)) (plus.mulVec (⇑u : Fin 4→ℂ)) =
      dotProduct (star (⇑u : Fin 4→ℂ))
        (((proj v)*plus*(proj v)).mulVec (⇑u : Fin 4→ℂ)) := by
    conv_rhs => rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hu,Matrix.dotProduct_mulVec,hvec]
  have h2 : (dotProduct (star (⇑u : Fin 4→ℂ)) (plus.mulVec (⇑u : Fin 4→ℂ))).re =
      ‖Matrix.toEuclideanLin plus u‖^2 := by
    have hmul : (dotProduct (star (⇑u : Fin 4→ℂ)) (((plusᴴ)*plus).mulVec (⇑u : Fin 4→ℂ))).re =
        ‖Matrix.toEuclideanLin plus u‖^2 := by
      rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star]
      change (dotProduct (star (WithLp.ofLp (Matrix.toEuclideanLin plus u)))
        (WithLp.ofLp (Matrix.toEuclideanLin plus u))).re = _
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    simpa only [plus_hermitian,plus_sq] using hmul
  rw [← h2,h1,spin_projection_plus_gram v hW,Matrix.smul_mulVec,hu]
  rw [dotProduct_smul]
  rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct]
  rw [inner_self_eq_norm_sq_to_K]
  have he : (((1+vSq v:ℝ):ℂ)⁻¹) = (((1+vSq v)⁻¹:ℝ):ℂ) := by norm_cast
  rw [smul_eq_mul]
  change ((((1+vSq v:ℝ):ℂ)⁻¹)*((‖u‖:ℂ)^2)).re = _
  rw [he,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

/-- Actual fixed uniform numerical constant (1/5) suffices for the
componentwise conservative scalar floor 1/(17 n²). -/
theorem spin_range_singular_floor (n : ℕ) [NeZero n] (v : Fin 4→ℝ)
    (hd : 1/(17*(n:ℝ)^2)≤(1+vSq v)⁻¹)
    (hW : freeSpinW v*freeSpinW v=1)
    (hWH : (freeSpinW v)ᴴ=freeSpinW v)
    (u : EuclideanSpace ℂ (Fin 4))
    (hu : (proj v).mulVec (⇑u : Fin 4→ℂ) = (⇑u : Fin 4→ℂ)) :
    (1/(5*(n:ℝ)))*‖u‖≤‖Matrix.toEuclideanLin plus u‖ := by
  have hn : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he := spin_range_norm_sq v hW hWH u hu
  have hconst : (1/(5*(n:ℝ)))^2 ≤ 1/(17*(n:ℝ)^2) := by
    rw [div_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  have hs := mul_le_mul_of_nonneg_right (hconst.trans hd) (sq_nonneg ‖u‖)
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,he]
  exact hs

end ActualMagneticSpinFloor432
#print axioms ActualMagneticSpinFloor432.grading_sq
#print axioms ActualMagneticSpinFloor432.grading_gamma
#print axioms ActualMagneticSpinFloor432.bandK_anti
#print axioms ActualMagneticSpinFloor432.freeSpin_anticomm
#print axioms ActualMagneticSpinFloor432.spin_projection_plus_gram

#print axioms ActualMagneticSpinFloor432.grading_hermitian
#print axioms ActualMagneticSpinFloor432.plus_hermitian
#print axioms ActualMagneticSpinFloor432.plus_sq
#print axioms ActualMagneticSpinFloor432.spin_range_norm_sq

#print axioms ActualMagneticSpinFloor432.spin_range_singular_floor

