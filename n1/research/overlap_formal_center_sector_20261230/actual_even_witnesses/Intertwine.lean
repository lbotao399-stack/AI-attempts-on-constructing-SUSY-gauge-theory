import Sector

/-! A rectangular map between Wilson frames transports the original sign series.
The two dimensions may differ. No spectral gap is assumed beyond Safe. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem across_pow (A : Op I) (B : Op J) (X : Matrix I J ℂ)
    (h : A * X = X * B) (n : ℕ) : A ^ n * X = X * B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_assoc,h,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

theorem across_polarity [Nonempty I] [Nonempty J] (A : Op I) (B : Op J)
    (X : Matrix I J ℂ) (ha : Safe A) (hb : Safe B)
    (h : A * X = X * B) : polarity A * X = X * polarity B := by
  let L : Op I →ₗ[ℂ] Matrix I J ℂ :=
    { toFun := fun C => C * X
      map_add' := fun C D => Matrix.add_mul C D X
      map_smul' := fun a C => Matrix.smul_mul a C X }
  let R : Op J →ₗ[ℂ] Matrix I J ℂ :=
    { toFun := fun C => X * C
      map_add' := fun C D => Matrix.mul_add X C D
      map_smul' := fun a C => Matrix.mul_smul X a C }
  have s : slack A * X = X * slack B := by
    rw [slack,slack,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,across_pow A B X h]
  have same : L ∘ rsTerm A = R ∘ rsTerm B := by
    funext n
    change rsTerm A n * X = X * rsTerm B n
    rw [rsTerm,rsTerm,Matrix.smul_mul,Matrix.mul_smul,across_pow _ _ X s]
  have l := (rs_sum (ha.good.trans_lt rho_lt)).map L L.continuous_of_finiteDimensional
  have r := (rs_sum (hb.good.trans_lt rho_lt)).map R R.continuous_of_finiteDimensional
  rw [same] at l
  have rs : rsEval A * X = X * rsEval B := l.unique r
  rw [polarity,polarity,Matrix.mul_assoc,rs,← Matrix.mul_assoc,Matrix.smul_mul,h,
    Matrix.smul_mul,Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul]

theorem across_kernel (W : WilsonFrame I) (V : WilsonFrame J) (X : Matrix I J ℂ)
    (t : ∀ i, W.T i * X = X * V.T i) (g : ∀ i, W.gamma i * X = X * V.gamma i)
    (c : W.chir * X = X * V.chir) : W.H * X = X * V.H := by
  have back (i) : star (W.T i) * X = X * star (V.T i) := by
    have q := congrArg (fun Y => star (W.T i) * Y * star (V.T i)) (t i).symm
    rw [Matrix.mul_assoc,Matrix.mul_assoc X,(V.shiftU i).2,Matrix.mul_one,
      ← Matrix.mul_assoc,(W.shiftU i).1,Matrix.one_mul] at q
    exact q
  have inc (i) : W.inc i * X = X * V.inc i := by
    rw [WilsonFrame.inc,WilsonFrame.inc,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc,
      ← Matrix.mul_assoc X (V.gamma i),← g,Matrix.mul_assoc]
    simp only [WilsonFrame.lap,WilsonFrame.diff, Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,
      Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,t,back]
  rw [WilsonFrame.H,WilsonFrame.H,Matrix.mul_assoc,← Matrix.mul_assoc X V.chir,← c,
    Matrix.mul_assoc]
  congr 1
  simp only [WilsonFrame.H0,Matrix.add_mul,Matrix.mul_add,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.neg_mul,Matrix.mul_neg,Matrix.one_mul,Matrix.mul_one,inc]

theorem across_overlap [Nonempty I] [Nonempty J] (W : WilsonFrame I) (V : WilsonFrame J)
    (X : Matrix I J ℂ) (hw : Safe W.H) (hv : Safe V.H)
    (h : W.H * X = X * V.H) (c : W.chir * X = X * V.chir) :
    W.overlap * X = X * V.overlap := by
  rw [WilsonFrame.overlap,WilsonFrame.overlap,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc,
    across_polarity _ _ X hw hv h,← Matrix.mul_assoc,c,Matrix.mul_assoc]

theorem read_overlap [Nonempty I] [Nonempty J] (W : WilsonFrame I) (V : WilsonFrame J)
    (X : Matrix I J ℂ) (hw : Safe W.H) (hv : Safe V.H)
    (h : W.H * X = X * V.H) (c : W.chir * X = X * V.chir) :
    V.overlap * Xᴴ = Xᴴ * W.overlap := by
  apply across_overlap V W Xᴴ hv hw
  · have p := congrArg Matrix.conjTranspose h.symm
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      show W.Hᴴ = W.H from hw.1.star_eq,show V.Hᴴ = V.H from hv.1.star_eq] at p
    exact p
  have p := congrArg Matrix.conjTranspose c.symm
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    show W.chirᴴ = W.chir from W.chirSA.star_eq,show V.chirᴴ = V.chir from V.chirSA.star_eq] at p
  exact p

theorem symbol_injective (p : Mom) (hz : Zone p) (hp : p ≠ 0)
    (v : SpinIdx → ℂ) (h : (atom p).overlap *ᵥ v = 0) : v = 0 := by
  let U := atom p
  let L := (scale p)⁻¹ • (projector U.H * U.plus)
  have r := inverseMode p hz hp
  obtain ⟨R,e⟩ : ∃ R : Op SpinIdx, R * U.overlap = 1 :=
    ⟨_,full_left_inverse U (atom_safe p) L r.1 r.2⟩
  have a := congrArg (fun z => R *ᵥ z) h
  change R *ᵥ U.overlap *ᵥ v = R *ᵥ (0 : SpinIdx → ℂ) at a
  rwa [Matrix.mulVec_mulVec,e,Matrix.one_mulVec,Matrix.mulVec_zero] at a

#print axioms across_pow
#print axioms across_polarity
#print axioms across_kernel
#print axioms across_overlap
#print axioms read_overlap
#print axioms symbol_injective
end Actual1655.EvenFlux
