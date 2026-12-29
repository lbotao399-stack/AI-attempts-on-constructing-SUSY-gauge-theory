import YM.CF.Cubes.Refine

/-! # Unit sections of two copies of the defining representation

The index theorem for the adjoint compares the adjoint kernel with four copies of the kernel
in the defining representation `F` of `SU(2)`. The comparison uses a covariantly slow unit
section of `F ⊕ F`. This file fixes that representation; `Section/` constructs the sections. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Index.Section
open Lattice Lat SU
open scoped Matrix.Norms.L2Operator MatrixOrder Topology BigOperators Kronecker Matrix
attribute [local instance] opCStarAlgebra

/-- Component `(c,i)`: copy `c`, color `i`. -/
abbrev Pair := Fin 2 × F
abbrev Vect := Ket Pair
/-- Two copies of the defining representation. -/
def double (g : E) : Op Pair := (1 : Op (Fin 2)) ⊗ₖ fund g
lemma double_mul (g h : E) : double (g*h)=double g*double h := by
  rw [double,double,double,op_kron_mul,fund_mul,mul_one]
lemma double_one : double 1=1 := by rw [double,fund_one,Matrix.one_kronecker_one]
lemma double_star (g : E) : star (double g)=double g⁻¹ := by
  rw [double,double,op_star_kron,star_one,fund_inv]
lemma double_U (g : E) : double g ∈ unitary (Op Pair) := by
  constructor <;> rw [double_star,← double_mul] <;> simp [double_one]
lemma double_cont : Continuous double := by
  apply continuous_matrix; rintro ⟨c,i⟩ ⟨d,j⟩
  exact continuous_const.mul (fund_cont.matrix_elem i j)
lemma double_near (g h : E) : ‖double g-double h‖ ≤ Cube.cmp Cube.firstF g h := by
  have e : double g-double h=(1 : Op (Fin 2)) ⊗ₖ (fund g-fund h) := by
    rw [double,double,← op_kron_sub]
  rw [e]; exact replicas_bound (X:=Fin 2) (fund g-fund h)

def turn (g:E) (x:Vect) := acts (double g) x
lemma turn_norm (g : E) (x : Vect) : ‖turn g x‖=‖x‖ := act_unit_norm ⟨double g,double_U g⟩ x
@[fun_prop] lemma turn_cont : Continuous (fun p : E×Vect => turn p.1 p.2) := by
  have h : Continuous (fun p : E×Vect => double p.1 *ᵥ p.2.ofLp) :=
    (double_cont.comp continuous_fst).matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  exact (PiLp.continuous_toLp 2 _).comp h
lemma turn_sub (g : E) (x y : Vect) : turn g (x-y)=turn g x-turn g y := map_sub ..
lemma turn_seq (g h : E) (x) : turn (g*h) x=turn g (turn h x) := by
  unfold turn; rw [double_mul,act_mul]
/-- Slowness in covariant norm along the links. -/
def Slow {N : Side} (U : Bkg N) (v : Site N → Vect) (e : ℝ) : Prop :=
  ∀ x i, ‖turn (U (x,i)) (v (x+step i))-v x‖ < e
end YM.CF.Index.Section
