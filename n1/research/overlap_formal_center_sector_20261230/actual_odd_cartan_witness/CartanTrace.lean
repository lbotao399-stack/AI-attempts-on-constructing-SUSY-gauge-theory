import CartanNullity

/-! Signed chiral dimensions and the overlap trace on individual color lines.
All traces are ordinary finite matrix traces in the fixed spin convention. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

section Grading
variable {I : Type} [Fintype I] [dec : DecidableEq I]

def signedSubspace (D G : Op I) (a : ℂ) :=
  D.mulVecLin.ker ⊓ (G - a • 1).mulVecLin.ker

theorem signed_member (D G : Op I) (a : ℂ) (v : I → ℂ) :
    v ∈ signedSubspace D G a ↔ D *ᵥ v = 0 ∧ G *ᵥ v = a • v := by
  simp only [signedSubspace,Submodule.mem_inf,LinearMap.mem_ker,Matrix.mulVecLin_apply,
    Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero]

theorem signed_trace (D G L : Op I) (gs : G * G = 1)
    (dg : D * G = G * star D) (dl : D * L = 0) (sl : star D * L = 0)
    (idL : ∀ v : I → ℂ, D *ᵥ v = 0 → L *ᵥ v = v) (a : ℂ) (aa : a * a = 1) :
    ((1/2:ℂ) • (L + a • (G * L))).trace =
      (Module.finrank ℂ (signedSubspace D G a) : ℂ) := by
  rw [← Matrix.trace_toLin'_eq]
  apply LinearMap.IsProj.trace (p:=signedSubspace D G a)
  constructor
  · intro v
    have zero : D * (G * L) = 0 := by
      rw [← mul_assoc,dg,mul_assoc,sl,mul_zero]
    have gg : G * (G * L) = L := by rw [← mul_assoc,gs,one_mul]
    rw [signed_member,Matrix.toLin'_apply,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec]
    constructor
    · rw [Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec,dl,zero,Matrix.zero_mulVec,smul_zero,add_zero,smul_zero]
    · rw [Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec,gg,smul_comm a (1/2:ℂ),smul_add a,smul_smul a a,aa,one_smul,add_comm]
  · intro v hv
    rw [signed_member] at hv
    rw [Matrix.toLin'_apply,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec,idL v hv.1,hv.2,smul_smul a a,aa,one_smul]
    module

theorem signed_trace_difference [Nonempty I] (D G : Op I)
    (normal : star D * D = D * star D) (gw : D + star D = D * star D + D * star D)
    (gs : G * G = 1) (dg : D * G = G * star D) :
    (G * (1 - D)).trace =
      (Module.finrank ℂ (signedSubspace D G 1) : ℂ) -
      (Module.finrank ℂ (signedSubspace D G (-1)) : ℂ) := by
  letI ord : LinearOrder I :=
    LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  have eq : dec = ord.toDecidableEq := Subsingleton.elim _ _
  subst dec
  obtain ⟨V,z,diag⟩ := normal_diag D normal
  obtain ⟨L,dl,sl,idL,ht⟩ := trace_kernel_part D G V z diag dg (mode_circle D V z diag gw)
  rw [ht,← signed_trace D G L gs dg dl sl idL 1 (by norm_num),
    ← signed_trace D G L gs dg dl sl idL (-1) (by norm_num),← Matrix.trace_sub]
  congr 1
  module
end Grading

variable {N : Side}

def lineTrace (φ : Edge (Site N) → ℝ) (c : Slot) :=
  ((lineFrame φ c).chir * (1 - (lineFrame φ c).overlap)).trace

def lineChiralDim (φ : Edge (Site N) → ℝ) (c : Slot) (a : ℂ) :=
  Module.finrank ℂ (signedSubspace (lineFrame φ c).overlap (lineFrame φ c).chir a)

def lineIndex (φ : Edge (Site N) → ℝ) (c : Slot) : ℤ :=
  (lineChiralDim φ c 1 : ℤ) - lineChiralDim φ c (-1)

theorem line_trace_index (φ : Edge (Site N) → ℝ)
    (cap : PlaqBound matter (N:=N) (fun e => zrot (φ e)) (1/60)) (c : Slot) :
    lineTrace φ c = (lineIndex φ c : ℂ) := by
  have h := line_safe φ cap c
  rw [lineIndex,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  exact signed_trace_difference _ _ (frame_normal _ h) (gw_circle _ h)
    (lineFrame φ c).chirSq (gamma_star _ h)

theorem neutral_index (φ : Edge (Site N) → ℝ) : lineIndex φ (0,2) = 0 := by
  have zero (a : ℂ) : lineChiralDim φ (0,2) a = 0 := by
    have le : lineChiralDim φ (0,2) a ≤ lineDim φ (0,2) :=
      Submodule.finrank_mono inf_le_left
    exact Nat.eq_zero_of_le_zero (le.trans_eq (cartan_neutral φ))
  rw [lineIndex,zero,zero,sub_self]

theorem native_trace_index (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60)) :
    (chiralDifference e U : ℂ) =
      ((rotated axes U).chir * (1 - (rotated axes U).overlap)).trace := by
  let W := rotated axes U
  have tr (M : Op (Model N)) : (Actual1655.Physical.pull e M).trace = M.trace :=
    Equiv.sum_comp (index e) (fun i => M i i)
  have diff : 1 - dir e U = Actual1655.Physical.pull e (1 - W.overlap) := by
    rw [← pull_one e]
    rfl
  rw [← trace_index e U h,gamma,diff,pull_mul,tr]

theorem line_trace_compress (φ : Edge (Site N) → ℝ)
    (cap : PlaqBound matter (N:=N) (fun e => zrot (φ e)) (1/60)) (c : Slot) :
    let W := rotated axes (N:=N) (fun e => zrot (φ e))
    let X := lineEmbed N c
    (W.chir * (1 - W.overlap) * (X * Xᴴ)).trace = lineTrace φ c := by
  intro W X
  let B := lineFrame φ c
  have g : W.chir * X = X * B.chir := line_spin N c grading
  have d : (1 - W.overlap) * X = X * (1 - B.overlap) := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
    exact congrArg (X - ·) (line_overlap φ cap c)
  have u : Xᴴ * X = 1 := (line_unit N c c).trans (if_pos rfl)
  rw [← Matrix.mul_assoc,Matrix.mul_assoc W.chir,d,← Matrix.mul_assoc,g,
    Matrix.mul_assoc X B.chir,Matrix.trace_mul_cycle,u,Matrix.one_mul]
  rfl

theorem cartan_trace_all (e : Order N) (φ : Edge (Site N) → ℝ)
    (cap : PlaqBound matter (N:=N) (fun e => zrot (φ e)) (1/60)) :
    (chiralDifference e (fun u => zrot (φ u)) : ℂ) = ∑ c, lineTrace φ c := by
  let W := rotated axes (N:=N) (fun u => zrot (φ u))
  rw [native_trace_index e _ cap]
  let T := W.chir * (1 - W.overlap)
  change T.trace = _
  rw [← Matrix.mul_one T,← line_total N,Matrix.mul_sum,Matrix.trace_sum]
  exact Finset.sum_congr rfl (fun c _ => line_trace_compress φ cap c)

theorem cartan_trace (e : Order N) (φ : Edge (Site N) → ℝ)
    (cap : PlaqBound matter (N:=N) (fun e => zrot (φ e)) (1/60)) :
    (chiralDifference e (fun u => zrot (φ u)) : ℂ) =
      lineTrace φ (0,0) + lineTrace φ (0,1) := by
  rw [cartan_trace_all e φ cap,Fintype.sum_prod_type,Fintype.sum_subsingleton _ 0,
    Fin.sum_univ_three,line_trace_index φ cap (0,2),neutral_index,Int.cast_zero,add_zero]

theorem cartan_index (e : Order N) (φ : Edge (Site N) → ℝ)
    (cap : PlaqBound matter (N:=N) (fun e => zrot (φ e)) (1/60)) :
    chiralDifference e (fun u => zrot (φ u)) = lineIndex φ (0,0) + lineIndex φ (0,1) := by
  apply Int.cast_injective (α:=ℂ)
  rw [cartan_trace e φ cap,Int.cast_add,line_trace_index φ cap,line_trace_index φ cap]

#print axioms signed_member
#print axioms signed_trace
#print axioms signed_trace_difference
#print axioms line_trace_index
#print axioms neutral_index
#print axioms native_trace_index
#print axioms line_trace_compress
#print axioms cartan_trace_all
#print axioms cartan_trace
#print axioms cartan_index
end Actual1655.EvenFlux
