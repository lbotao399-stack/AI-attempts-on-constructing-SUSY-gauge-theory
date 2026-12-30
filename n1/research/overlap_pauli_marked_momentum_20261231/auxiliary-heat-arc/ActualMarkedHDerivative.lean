import ActualSU2MarkArc

/-! The literal directional H derivative. Owner Paper.Smooth's hopping
slope is reconstructed on the actual first fine constituent rather
than on an unrelated coarse field parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Arc
open Paper Matrix Complex
open Step18Aux.LocalHeat.Mark
open scoped Matrix.Norms.L2Operator BigOperators
variable {N:ℕ+}

def turnCoarse (U:GaugeField N) (e:Paper.Lattice N×Fin 4) (g:SU2) :=
  Function.update U e (g*U e)

theorem adjoint_markArc_mul_deriv (a:Fin 3) (g:SU2) (p q:Fin 3) :
    HasDerivAt (fun t=>Paper.adjoint (markArc a t*g) p q)
      ((adjointDirection a*Paper.adjoint g) p q) 0 := by
  simp only [Paper.adjoint_mul,Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _=>
    ((Paper.adjoint_deriv (markArc_zero a) (fun i j=>by simpa using markArc_entry_deriv a i j) p k)).mul_const _

def hoppingMarkSlope (cut:Paper.Lattice N) (U:GaugeField N)
    (e:Paper.Lattice N×Fin 4) (a:Fin 3) (i:Fin 4) : FieldOp N :=
  of fun p q=>if p.1+unitStep i=q.1 then
    (if p.1 i=cut i then -1 else 1)*
      ((1:Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1*
        (if (p.1,i)=e then adjointDirection a*Paper.adjoint (U (p.1,i)) else 0) p.2.2 q.2.2)
    else 0

theorem actual_hop_arc_deriv (cut:Paper.Lattice N) (U:GaugeField N)
    (e:Paper.Lattice N×Fin 4) (a:Fin 3) (i:Fin 4) :
    HasDerivAt (fun t=>Paper.hopping cut (turnCoarse U e (markArc a t)) i)
      (hoppingMarkSlope cut U e a i) 0 := by
  apply matrix_deriv_at_zero
  intro p q
  simp only [Paper.hopping,hoppingMarkSlope,Matrix.of_apply]
  by_cases hp:p.1+unitStep i=q.1
  · simp only [if_pos hp]
    by_cases he:(p.1,i)=e
    · rw [if_pos he]
      apply HasDerivAt.const_mul
      apply HasDerivAt.const_mul
      simpa only [turnCoarse,he,Function.update_self] using adjoint_markArc_mul_deriv a (U e) p.2.2 q.2.2
    · rw [if_neg he]
      apply HasDerivAt.const_mul
      apply HasDerivAt.const_mul
      simpa only [turnCoarse,Function.update_of_ne he,Matrix.zero_apply] using
        (hasDerivAt_const (0:ℝ) (Paper.adjoint (U (p.1,i)) p.2.2 q.2.2))
  · simp only [if_neg hp]
    exact hasDerivAt_const _ _

def HMarkSlope (cut:Paper.Lattice N) (U:GaugeField N)
    (e:Paper.Lattice N×Fin 4) (a:Fin 3) : FieldOp N :=
  onSpin gammaFive * ∑ i:Fin 4,
    (-((1/2:ℝ)•(hoppingMarkSlope cut U e a i+star (hoppingMarkSlope cut U e a i)))+
      onSpin (gamma i)*((1/2:ℝ)•(hoppingMarkSlope cut U e a i-star (hoppingMarkSlope cut U e a i))))

theorem actual_coarse_H_arc_deriv (cut:Paper.Lattice N) (U:GaugeField N)
    (e:Paper.Lattice N×Fin 4) (a:Fin 3) :
    HasDerivAt (fun t=>actualH cut (turnCoarse U e (markArc a t))) (HMarkSlope cut U e a) 0 := by
  unfold actualH Paper.hermitianWilson Paper.wilson HMarkSlope
  refine HasDerivAt.const_mul _ (HasDerivAt.const_add _ (HasDerivAt.fun_sum fun i _=>?_))
  have h := actual_hop_arc_deriv cut U e a i
  exact (((h.fun_add h.star).fun_const_smul (1/2:ℝ)).const_sub 1).fun_add
    (((h.fun_sub h.star).fun_const_smul (1/2:ℝ)).const_mul _)

/-- The actual marked fine path carried to the same linked H source. -/
def fineHPath (cut:Paper.Lattice N) (U:GaugeField (N*2))
    (e:Paper.Lattice N×Fin 4) (a:Fin 3) (t:ℝ) : FieldOp N :=
  actualH cut (fermionLinks (turnFine U e (markArc a t)))

theorem fineHPath_eq (cut:Paper.Lattice N) (U:GaugeField (N*2))
    (e:Paper.Lattice N×Fin 4) (a:Fin 3) :
    fineHPath cut U e a=(fun t=>actualH cut (turnCoarse (fermionLinks U) e (markArc a t))) := by
  funext t
  unfold fineHPath turnFine turnCoarse
  rw [first_left_change]

theorem fineHPath_zero (cut:Paper.Lattice N) (U:GaugeField (N*2))
    (e:Paper.Lattice N×Fin 4) (a:Fin 3) :
    fineHPath cut U e a 0=actualH cut (fermionLinks U) := by
  unfold fineHPath
  rw [markArc_zero,turnFine_one]

theorem actual_fine_H_arc_deriv (cut:Paper.Lattice N) (U:GaugeField (N*2))
    (e:Paper.Lattice N×Fin 4) (a:Fin 3) :
    HasDerivAt (fineHPath cut U e a) (HMarkSlope cut (fermionLinks U) e a) 0 := by
  rw [fineHPath_eq]
  exact actual_coarse_H_arc_deriv cut (fermionLinks U) e a

#print axioms adjoint_markArc_mul_deriv
#print axioms actual_hop_arc_deriv
#print axioms actual_coarse_H_arc_deriv
#print axioms actual_fine_H_arc_deriv
end Step18Aux.LocalHeat.Arc
