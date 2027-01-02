import PhysicalFineNormalRead
import MarkedLiteralEnvelope
import WickNaturality
import Paper.Gauge
set_option autoImplicit false
noncomputable section
namespace Paper.LiteralGaugeMarkCovariance
open YM.CF YM.CF.Fock YM.CF.SU YM.CF.Tulip YM.CF.Window YM.Lattice
open Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}

/-- The Pauli adjoint action at the actual fermion site. The doubled
fine gauge transformation is evaluated at fineSite, not the root
of an unrelated block chart. -/
def fieldGauge (g : Lattice (N*2)→SU2) : FieldOp N := rotate (g ∘ fineSite)

/-- Every actual strength coefficient transforms in the Pauli adjoint
representation, from cyclicity of the same plaquette trace and
actual adjoint_spec/orthogonality. -/
lemma strength_gauge (g : Lattice (N*2)→SU2) (U : GaugeField (N*2))
    (x : Lattice N) (ρ σ : Fin 4) (a : Fin 3) :
    fieldStrength (gaugeTransform g U) x ρ σ a =
      ∑ b,adjoint (g (fineSite x)) a b * fieldStrength U x ρ σ b := by
  let h:=g (fineSite x)
  let V:=plaquette U (fineSite x) ρ σ
  unfold fieldStrength
  rw [plaquette_gauge]
  change trace (pauli a*(h.val*V.val*star h.val))/(2*I) = _
  have hx : star h.val*pauli a*h.val = ∑ b,adjoint h a b • pauli b := by
    have hh := adjoint_spec h⁻¹ a
    have H : adjoint h⁻¹=(adjoint h)ᵀ := by
      have e : adjoint h*adjoint h⁻¹=1 := by rw [←adjoint_mul,mul_inv_cancel,adjoint_one]
      have hS : (adjoint h)ᵀ*adjoint h=1 := by
        have hT : (adjoint h)ᵀ=star (adjoint h) := by ext i j; rw [Matrix.transpose_apply,Matrix.star_apply,adjoint_real]
        rw [hT];exact (adjoint_unitary h).1
      calc
        _ = ((adjoint h)ᵀ*adjoint h)*adjoint h⁻¹ := by rw [hS,one_mul]
        _ = _ := by rw [mul_assoc,e,mul_one]
    rw [H] at hh
    exact hh.symm
  rw [show trace (pauli a*(h.val*V.val*star h.val)) = trace ((star h.val*pauli a*h.val)*V.val) by
    rw [←mul_assoc,trace_mul_comm];simp [mul_assoc]]
  rw [hx,Finset.sum_mul,Matrix.trace_sum,Finset.sum_div]
  apply sum_congr rfl
  intro b _
  rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,mul_div_assoc]

/-- Exact raw generator row: substitution R^transpose uses the
column R_{ba}; this is the one-body orientation of actual Fock
conjugation in the original real Pauli basis. -/
lemma fieldGauge_gen (g : Lattice (N*2)→SU2) (x : Lattice N) (α : Fin 4) (a : Fin 3) :
    subst (fieldGauge g)ᵀ (gluino (x,α,a)) =
      ∑ b,adjoint (g (fineSite x)) b a • gluino (x,α,b) := by
  change subst (fieldGauge g)ᵀ (gen (x,α,a)) = _
  rw [subst_gen]
  unfold fieldGauge rotate
  simp only [Matrix.transpose_apply,Fintype.sum_prod_type]
  rw [sum_eq_single x]
  · rw [sum_eq_single α] <;> simp [Matrix.one_apply,gaugeEquiv]
  · intro y _ hy; simp [hy,Ne.symm hy]
  · simp

/-- Actual literal bilinear and strength field transform by the exact
same Grassmann gauge substitution. The -6 term is untouched. -/
lemma latticeField_gauge (g : Lattice (N*2)→SU2) (U : GaugeField (N*2))
    (x : Lattice N) (f : Field) :
    latticeField x (gaugeTransform g U) f= subst (fieldGauge g)ᵀ (latticeField x U f) := by
  cases f with
  | strength ρ σ α=>
    simp only [latticeField,strength_gauge,map_sum,map_smul,fieldGauge_gen,Finset.sum_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    congr 1;funext a;congr 1;funext b; congr 1;ring
  | bilinear u=>
    let H:=chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1:ℂ) • gammaFive))
    let R:=adjoint (g (fineSite x))
    have hT : Rᵀ=star R := by ext i j; exact (adjoint_real _ _ _).symm
    have hR : R*Rᵀ=1 := by rw [hT];exact (adjoint_unitary _).2
    unfold latticeField
    simp only [map_sub,map_sum,map_smul,map_mul,map_one,fieldGauge_gen]
    congr 1
    apply sum_congr rfl;intro α _
    apply sum_congr rfl;intro b _
    -- Sum over the original repeated color index; R R^T=I is
    -- exactly its contraction, not a new sign or source normalization.
    simp only [Finset.sum_mul_sum,Finset.smul_sum,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]
    rw [Finset.sum_comm]
    apply sum_congr rfl;intro c _;rw [Finset.sum_comm]
    apply sum_congr rfl;intro d _
    have hr:=congrArg (fun A:Matrix (Fin 3) (Fin 3) ℂ=>A c d) hR
    rw [Matrix.mul_apply] at hr
    -- exact coefficient contraction using hr, diagonal c=d.
    simp only [Matrix.transpose_apply] at hr
    rw [←Finset.sum_smul]
    simp only [←Finset.mul_sum,hr,Matrix.one_apply]
    split_ifs <;> simp_all

/-- Native raw gauge action is the very same fine-site transformation,
using node_is and the explicit group isomorphism. -/
lemma native_literalize_gauge (g : Site (More N)→E) (U : Pane N) :
    (fun i=>ofE (Lattice.gauge g U i))=
      gaugeTransform (fun x=>ofE (g x)) (fun i=>ofE (U i)) := by
  funext ⟨x,i⟩;simp [Lattice.gauge,gaugeTransform,map_mul,map_inv]

end Paper.LiteralGaugeMarkCovariance
