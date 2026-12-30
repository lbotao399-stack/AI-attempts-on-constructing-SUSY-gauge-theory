import EbCClaim
import EbWSums
import EbWGraph
import OsQuotient
import EbYShift

/-! Extend the given atom data to finite combinations without any positivity
or continuity hypothesis on the inserted kernel. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal InnerProductSpace
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift SlabTransfer
namespace SlabCoefficients
variable {T : Theory} {I : Type} {E : I → T.U.smooth} {G : I → I → ℂ}

def q (E : I → T.U.smooth) : (I →₀ ℂ) →ₗ[ℂ] T.H :=
  T.U.smooth.subtype.comp (WordEstimate.read E)

theorem q_atom (E : I → T.U.smooth) (j : I) : q E (atom j) = (E j : T.H) := by
  simp only [q,LinearMap.comp_apply,read_atom,Submodule.subtype_apply]

theorem gram (a : Gram E G) (y x : I →₀ ℂ) :
    ⟪q E y,q E x⟫_ℂ = form G y x := by
  induction y using OsReflection.generate with
  | zero => simp [form]
  | add u v i j => rw [map_add,inner_add_left,add_left,i,j]
  | scale c u i => rw [map_smul,inner_smul_left,smul_left,i]
  | single j =>
    induction x using OsReflection.generate with
    | zero => simp [form]
    | add u v i k => rw [map_add,inner_add_right,add_right,i,k]
    | scale c u i => rw [map_smul,inner_smul_right,smul_right,i]
    | single i => rw [q_atom,q_atom,on_atoms,a j i]

theorem pull (G : I → I → ℂ) (P Q : Module.End ℂ (I →₀ ℂ)) (x y : I →₀ ℂ) :
    form (fun j i => form G (P (atom j)) (Q (atom i))) y x = form G (P y) (Q x) := by
  induction y using OsReflection.generate with
  | zero => simp [form]
  | add u v i j => rw [map_add,add_left,add_left,i,j]
  | scale c u i => rw [map_smul,smul_left,smul_left,i]
  | single j =>
    induction x using OsReflection.generate with
    | zero => simp [form]
    | add u v i k => rw [map_add,add_right,add_right,i,k]
    | scale c u i => rw [map_smul,smul_right,smul_right,i]
    | single i => rw [on_atoms]

theorem shift_form (A : I → I → ℂ) (C : ℝ≥0 → I → I) (t : ℝ≥0) (x y : I →₀ ℂ) :
    form (fun j i => A (C t j) (C t i)) y x = form A (shift C t y) (shift C t x) := by
  rw [← pull]
  simp only [shift_atom,on_atoms]

theorem term_form (G : I → I → ℂ) (C : ℝ≥0 → I → I) (a : Term I) (x y : I →₀ ℂ) :
    form (value G C a) y x = a.coeff * form G (side C a.widthL a.gap a.orderL y)
      (a.insert (side C a.widthR a.gap a.orderR x)) := by
  let P := side C a.widthL a.gap a.orderL
  let Q := a.insert * side C a.widthR a.gap a.orderR
  have e : value G C a = a.coeff • (fun j i => form G (P (atom j)) (Q (atom i))) := rfl
  rw [e,kernel_smul,pull]
  rfl

#print axioms SlabCoefficients.q
#print axioms SlabCoefficients.q_atom
#print axioms SlabCoefficients.gram
#print axioms SlabCoefficients.pull
#print axioms SlabCoefficients.shift_form
#print axioms SlabCoefficients.term_form
end SlabCoefficients
