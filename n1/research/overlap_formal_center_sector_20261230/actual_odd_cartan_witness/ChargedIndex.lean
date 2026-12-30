import ChargedPair
import CartanTrace

/-! The actual zero-mode counts, per chirality, reduce to one charged line.
These equalities alone imply no index formula for a specified flux. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

def chiralGram {I : Type} [Fintype I] [DecidableEq I] (W : WilsonFrame I) (a : ℂ) :=
  gramPair W.overlap (W.chir - a • 1)

theorem chiral_gram_self {I : Type} [Fintype I] [DecidableEq I] (W : WilsonFrame I) (a : ℂ) :
    star (chiralGram W a) = chiralGram W a := by
  rw [chiralGram, gramPair, star_add,star_mul,star_mul,star_star,star_star]

theorem chiral_gram_across {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (W : WilsonFrame I) (V : WilsonFrame J) (X : Matrix I J ℂ)
    (d : W.overlap * X = X * V.overlap)
    (r : V.overlap * Xᴴ = Xᴴ * W.overlap)
    (g : W.chir * X = X * V.chir) (a : ℂ) :
    chiralGram W a * X = X * chiralGram V a := by
  have ds : star W.overlap * X = X * star V.overlap := by
    have h := congrArg Matrix.conjTranspose r.symm
    rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose] at h
  have shift (b : ℂ) : (W.chir - b • 1) * X = X * (V.chir - b • 1) := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,g]
  rw [chiralGram,chiralGram,gramPair,gramPair,star_sub,star_sub,star_smul,
    star_one,W.chirSA.star_eq,V.chirSA.star_eq,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_assoc,Matrix.mul_assoc _ _ X,d,shift,← Matrix.mul_assoc,ds,
    ← Matrix.mul_assoc _ X,shift]
  simp only [Matrix.mul_assoc,star_smul,star_one]

theorem chiral_gram_count (e : Order N) (U : Bkg N) (a : ℂ) :
    chiralDim e U a =
      Module.finrank ℂ (chiralGram (rotated axes U) a).mulVecLin.ker := by
  let H := chiralGram (rotated axes U) a
  have eq : gramPair (dir e U) (gamma e U - a • 1) = pull e H := by
    have m : gamma e U - a • 1 = pull e ((rotated axes U).chir - a • 1) := by
      rw [gamma,← pull_one e]
      rfl
    rw [m,dir,gramPair,pull_star,pull_star,pull_mul,pull_mul,← pull_add]
    rfl
  have r := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  have p := LinearMap.finrank_range_add_finrank_ker (pull e H).mulVecLin
  rw [← Matrix.rank,Module.finrank_pi] at r
  rw [← Matrix.rank,Module.finrank_pi,Fintype.card_congr (index e)] at p
  have he : (pull e H).rank = H.rank := Matrix.rank_submatrix H (index e) (index e)
  rw [he] at p
  rw [chiralDim,chiralKernel,← gram_kernel,eq]
  exact Nat.add_left_cancel (p.trans r.symm)

variable (φ : Edge (Site N) → ℝ)
    (cap : PlaqBound matter (N:=N) (fun e => zrot (φ e)) (1/60))

include cap in
theorem charged_chiral_eq (a : ℂ) :
    lineChiralDim φ (0,0) a = lineChiralDim φ (0,1) a := by
  let D := (lineFrame φ (0,0)).overlap
  let E := (lineFrame φ (0,1)).overlap
  let G := spin N (Fin 1) grading
  let P := G - a • 1
  have hn : star E * E = E * star E := frame_normal _ (line_safe φ cap (0,1))
  have hs : star G = G := (lineFrame φ (0,1)).chirSA.star_eq
  have hp : star P * P = P * star P := by
    rw [show P = G - a • 1 from rfl,star_sub,star_smul,star_one,hs]
    simp only [sub_mul,mul_sub, Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
    module
  have dual : (gramPair D P)ᵀ * lineCharge N = lineCharge N * gramPair E P := by
    rw [gramPair,gramPair,Matrix.transpose_add,add_mul,mul_add,
      charged_dual_gram D E _ (line_charge_unitary N) (charged_dual φ cap) hn,
      charged_dual_gram P P _ (line_charge_unitary N)
        (charged_dual_shift _ _ _ (line_charge_grading N) a) hp]
  have h := charged_dual_ker _ _ _ (line_charge_unitary N) dual
  rw [gram_kernel,gram_kernel] at h
  exact h

theorem neutral_chiral (a : ℂ) : lineChiralDim φ (0,2) a = 0 := by
  have le : lineChiralDim φ (0,2) a ≤ lineDim φ (0,2) :=
    Submodule.finrank_mono inf_le_left
  rw [cartan_neutral] at le
  exact Nat.eq_zero_of_le_zero le

include cap in
theorem charged_double :
    kernelDim (N:=N) (fun e => zrot (φ e)) 0 = 2 * lineDim φ (0,0) := by
  rw [cartan_nullity φ cap,← charged_dim_eq φ cap,two_mul]

include cap in
theorem charged_chiral_double (e : Order N) (a : ℂ) :
    chiralDim e (fun u => zrot (φ u)) a = 2 * lineChiralDim φ (0,0) a := by
  let W := rotated axes (N:=N) (fun u => zrot (φ u))
  let V := lineFrame φ
  have into (c : Slot) : chiralGram W a * lineEmbed N c =
      lineEmbed N c * chiralGram (V c) a :=
    chiral_gram_across _ _ _ (line_overlap φ cap c) (line_read φ cap c)
      (line_spin N c grading) a
  have back (c : Slot) : chiralGram (V c) a * (lineEmbed N c)ᴴ =
      (lineEmbed N c)ᴴ * chiralGram W a := by
    have h := congrArg Matrix.conjTranspose (into c).symm
    rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      ← Matrix.star_eq_conjTranspose,← Matrix.star_eq_conjTranspose,
      chiral_gram_self,chiral_gram_self] at h
  have h := split_nullity _ _ _ (line_unit N) (line_total N) into back
  rw [Fintype.sum_prod_type,Fintype.sum_subsingleton _ 0,Fin.sum_univ_three] at h
  have single (c : Slot) : Module.finrank ℂ (chiralGram (V c) a).mulVecLin.ker =
      lineChiralDim φ c a := by
    rw [chiralGram,gram_kernel]
    rfl
  rw [single,single,single] at h
  rw [chiral_gram_count]
  calc
    _ = lineChiralDim φ (0,0) a + lineChiralDim φ (0,1) a + lineChiralDim φ (0,2) a := h
    _ = _ := by rw [neutral_chiral,← charged_chiral_eq φ cap,add_zero,two_mul]

include cap in
theorem charged_chiral_difference (e : Order N) :
    chiralDifference e (fun u => zrot (φ u)) =
      2 * lineIndex φ (0,0) := by
  rw [lineIndex, chiralDifference, charged_chiral_double φ cap, charged_chiral_double φ cap]
  omega

include cap in
theorem charged_index_eq : lineIndex φ (0,0) = lineIndex φ (0,1) := by
  rw [lineIndex,lineIndex,charged_chiral_eq φ cap,charged_chiral_eq φ cap]

include cap in
theorem charged_trace_eq : lineTrace φ (0,0) = lineTrace φ (0,1) := by
  rw [line_trace_index φ cap,line_trace_index φ cap,charged_index_eq φ cap]

include cap in
theorem charged_split (e : Order N) :
    lineDim φ (0,0) = lineChiralDim φ (0,0) 1 + lineChiralDim φ (0,0) (-1) := by
  have h := chiral_split e _ cap
  rw [charged_double φ cap,charged_chiral_double φ cap,charged_chiral_double φ cap] at h
  omega

include cap in
theorem charged_parity (e : Order N) :
    (lineDim φ (0,0) : ℤ) % 2 = lineIndex φ (0,0) % 2 := by
  rw [lineIndex, charged_split φ cap e]
  omega

/- A unit index alone leaves opposite-chirality pairs undetermined. -/
include cap in
theorem charged_minimal (e : Order N) :
    kernelDim (N:=N) (fun u => zrot (φ u)) 0 = 2 ↔
      (lineIndex φ (0,0) = 1 ∧ lineChiralDim φ (0,0) (-1) = 0) ∨
      (lineIndex φ (0,0) = -1 ∧ lineChiralDim φ (0,0) 1 = 0) := by
  rw [charged_double φ cap, charged_split φ cap e, lineIndex]
  omega

#print axioms chiral_gram_self
#print axioms chiral_gram_across
#print axioms chiral_gram_count
#print axioms charged_chiral_eq
#print axioms neutral_chiral
#print axioms charged_double
#print axioms charged_chiral_double
#print axioms charged_chiral_difference
#print axioms charged_index_eq
#print axioms charged_trace_eq
#print axioms charged_split
#print axioms charged_parity
#print axioms charged_minimal
end Actual1655.EvenFlux
