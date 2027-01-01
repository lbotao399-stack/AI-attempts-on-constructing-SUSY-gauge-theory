import ActualRegularHeatRows
import YM.CF.Operator.Blocks

/-! Actual 12×12 site blocks of the owner's field operator. Keep the
full matrix in its L² operator norm; the extracted fixed spin-color
blocks have their exact Hilbert–Schmidt norm, not a guessed entry norm
or dimension-dependent whole-torus Frobenius norm. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Radial
open Paper Matrix
open scoped BigOperators
variable {N:ℕ+}

/-- Physical spin-color fiber: 4 spin by 3 adjoint color. -/
abbrev Fiber := Fin 4 × Fin 3
abbrev SiteBlock := Matrix Fiber Fiber ℂ

def siteBlock (A:FieldOp N) (x y:Paper.Lattice N) : SiteBlock :=
  of fun p q=>A (x,p) (y,q)

def assemble (B:Paper.Lattice N→Paper.Lattice N→SiteBlock) : FieldOp N :=
  of fun p q=>B p.1 q.1 p.2 q.2

@[simp] theorem block_assemble (B:Paper.Lattice N→Paper.Lattice N→SiteBlock)
    (x y:Paper.Lattice N) : siteBlock (assemble B) x y=B x y := rfl

@[simp] theorem assemble_blocks (A:FieldOp N) : assemble (siteBlock A)=A := rfl

theorem siteBlock_star (A:FieldOp N) (x y:Paper.Lattice N) :
    siteBlock (star A) x y=star (siteBlock A y x) := rfl

theorem siteBlock_mul (A B:FieldOp N) (x y:Paper.Lattice N) :
    siteBlock (A*B) x y=∑ z:Paper.Lattice N,siteBlock A x z*siteBlock B z y := by
  ext p q
  simp [siteBlock,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]

def hsSq (B:SiteBlock) : ℝ := ∑ p,∑ q,‖B p q‖^2
def hsNorm (B:SiteBlock) : ℝ := Real.sqrt (hsSq B)

theorem hsSq_nonneg (B:SiteBlock) : 0≤hsSq B := by unfold hsSq; positivity

theorem hsNorm_nonneg (B:SiteBlock) : 0≤hsNorm B := Real.sqrt_nonneg _

theorem hsNorm_sq (B:SiteBlock) : hsNorm B^2=hsSq B :=
  Real.sq_sqrt (hsSq_nonneg B)

theorem hsSq_zero : hsSq 0=0 := by simp [hsSq]
theorem hsNorm_zero : hsNorm 0=0 := by simp [hsNorm,hsSq_zero]

theorem hsSq_smul (r:ℝ) (B:SiteBlock) : hsSq (r•B)=r^2*hsSq B := by
  unfold hsSq
  simp_rw [Matrix.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum]

theorem hsSq_star (B:SiteBlock) : hsSq (star B)=hsSq B := by
  unfold hsSq
  simp_rw [Matrix.star_apply,norm_star]
  exact Finset.sum_comm

/- Export the HS algebra independently of the full-field L² norm
scope, using Mathlib's actual Frobenius norm. -/
section Frobenius
open scoped Matrix.Norms.Frobenius

theorem hsNorm_frobenius (B:SiteBlock) : hsNorm B=‖B‖ := by
  rw [hsNorm,Real.sqrt_eq_rpow,Matrix.frobenius_norm_def]
  simp [hsSq]

theorem hsNorm_add (A B:SiteBlock) : hsNorm (A+B)≤hsNorm A+hsNorm B := by
  simp_rw [hsNorm_frobenius]
  exact norm_add_le _ _

theorem hsNorm_mul (A B:SiteBlock) : hsNorm (A*B)≤hsNorm A*hsNorm B := by
  simp_rw [hsNorm_frobenius]
  exact Matrix.frobenius_norm_mul _ _

theorem hsNorm_smul (r:ℝ) (B:SiteBlock) : hsNorm (r•B)=|r| * hsNorm B := by
  simp_rw [hsNorm_frobenius,norm_smul,Real.norm_eq_abs]

theorem hsNorm_star (B:SiteBlock) : hsNorm (star B)=hsNorm B := by
  simp_rw [hsNorm_frobenius,norm_star]

end Frobenius

theorem hsNorm_sum {ι:Type*} (s:Finset ι) (f:ι→SiteBlock) :
    hsNorm (∑ i∈s,f i)≤∑ i∈s,hsNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsNorm_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (hsNorm_add _ _).trans (add_le_add_right ih _)

theorem hsNorm_entry (B:SiteBlock) (p q:Fiber) : ‖B p q‖≤hsNorm B := by
  have h1 : ‖B p q‖^2≤∑ j:Fiber,‖B p j‖^2 :=
    Finset.single_le_sum (f:=fun j=>‖B p j‖^2) (fun j _=>sq_nonneg _) (Finset.mem_univ q)
  have h2 : (∑ j:Fiber,‖B p j‖^2)≤hsSq B := by
    unfold hsSq
    exact Finset.single_le_sum (f:=fun i=>∑ j:Fiber,‖B i j‖^2)
      (fun i _=>Finset.sum_nonneg fun j _=>sq_nonneg _) (Finset.mem_univ p)
  rw [←hsNorm_sq] at h2
  exact (sq_le_sq₀ (norm_nonneg _) (hsNorm_nonneg _)).mp (h1.trans h2)

section L2
open scoped Matrix.Norms.L2Operator
open YM.CF

/-- Exact twelve-column HS² estimate, crucially not 12² times the
operator norm squared. -/
theorem column_sq_le (A:FieldOp N) (q:Component N) :
    (∑ p:Component N,‖A p q‖^2)≤‖A‖^2 := by
  let v:=EuclideanSpace.single q (1:ℂ)
  have hv:‖acts A v‖≤‖A‖ := by
    calc
      _≤_ := (acts A).le_opNorm v
      _=_ := by rw [acts,Matrix.l2_opNorm_toEuclideanCLM,show ‖v‖=1 by simp [v],mul_one]
  have he (p:Component N) : (acts A v).ofLp p=A p q := by rw [act_at]; simp [v]
  have hh := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hv
  rw [EuclideanSpace.norm_sq_eq] at hh
  simpa only [he] using hh

theorem siteColumn_sq_le (A:FieldOp N) (x y:Paper.Lattice N) (q:Fiber) :
    (∑ p:Fiber,‖siteBlock A x y p q‖^2)≤‖A‖^2 := by
  have he := column_sq_le A (y,q)
  rw [Fintype.sum_prod_type] at he
  apply le_trans _ he
  exact Finset.single_le_sum (f:=fun z:Paper.Lattice N=>∑ p:Fiber,‖A (z,p) (y,q)‖^2)
    (fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _) (Finset.mem_univ x)

theorem siteBlock_hsSq_le (A:FieldOp N) (x y:Paper.Lattice N) :
    hsSq (siteBlock A x y)≤12*‖A‖^2 := by
  unfold hsSq
  rw [Finset.sum_comm]
  calc
    _≤∑ q:Fiber,‖A‖^2 := Finset.sum_le_sum fun q _=>siteColumn_sq_le A x y q
    _=_ := by simp [nsmul_eq_mul]

end L2

#print axioms siteBlock_mul
#print axioms hsNorm_frobenius
#print axioms hsNorm_mul
#print axioms hsNorm_entry
#print axioms hsSq_star
#print axioms siteBlock_hsSq_le
end Step18Aux.LocalHeat.Radial
