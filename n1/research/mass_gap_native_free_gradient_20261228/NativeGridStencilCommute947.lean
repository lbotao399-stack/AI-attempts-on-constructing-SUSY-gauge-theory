import XuGap.NativeGridMollifier947
import XuGap.NativeGridIntegerShift947
namespace XuGap.NativeGridStencilCommute947
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
open XuGap.NativeGridCells947 XuGap.NativeGridShift947 XuGap.NativeGridPeriodicLp947 XuGap.NativeGridMollifier947

def integerShift (n:ℕ) (d:Fin 4→ℤ) : Position := fun i=>(d i:ℝ)/(n:ℝ)
def shiftedSiteZ (n:ℕ) (hn:0<n) (d:Fin 4→ℤ) (j:Site n) : Site n :=
  fun i=>⟨(((j i).val:ℤ)+d i)%(n:ℤ) |>.toNat,by
    have h0:=Int.emod_nonneg (((j i).val:ℤ)+d i) (show (n:ℤ)≠0 by omega)
    have h1:=Int.emod_lt_of_pos (((j i).val:ℤ)+d i) (show (0:ℤ)<n by omega)
    omega⟩

theorem periodicIndex_integerShift (n:ℕ) (hn:0<n) (d:Fin 4→ℤ) (x:Position) :
    periodicIndex n hn (x+integerShift n d)=shiftedSiteZ n hn d (periodicIndex n hn x) := by
  funext i
  apply Fin.ext
  have hn':(n:ℝ)≠0:=by exact_mod_cast Nat.ne_of_gt hn
  simp only [periodicIndex,integerShift,shiftedSiteZ,Pi.add_apply]
  have he : (n:ℝ)*(x i+(d i:ℝ)/(n:ℝ))=(n:ℝ)*x i+(d i:ℝ) := by
    field_simp; ring
  rw [he,Int.floor_add_intCast,←Int.emod_add_emod]
  have h := Int.toNat_of_nonneg (Int.emod_nonneg ⌊(n:ℝ)*x i⌋ (show (n:ℤ)≠0 by omega))
  rw [h]

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {I:Type*} [Fintype I]

def periodicNativeStencil (n:ℕ) (hn:0<n) (d:I→Fin 4→ℤ) (A:I→E→L[ℝ]E) (v:Site n→E) : Site n→E :=
  fun j=>∑ k:I,A k (v (shiftedSiteZ n hn (d k) j))

def continuousStencil (n:ℕ) (d:I→Fin 4→ℤ) (A:I→E→L[ℝ]E) (f:Position→E) (x:Position) : E :=
  ∑ k:I,A k (f (x+integerShift n (d k)))

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem periodic_step_stencil (n:ℕ) (hn:0<n) (d:I→Fin 4→ℤ) (A:I→E→L[ℝ]E) (v:Site n→E) (x:Position) :
    periodicStep n hn (periodicNativeStencil n hn d A v) x=
      continuousStencil n d A (periodicStep n hn v) x := by
  unfold periodicNativeStencil continuousStencil periodicStep
  simp_rw [periodicIndex_integerShift]

/-- Exact finite native convolution kernel on the periodic local
chart commutes with the actual smooth interpolation. The index
dilation is signed integer displacement in lattice spacings; all
summands are integrated in one unchanged probability measure. -/
theorem smoothStep_stencil_commute (n:ℕ) (hn:0<n) (d:I→Fin 4→ℤ) (A:I→E→L[ℝ]E) (v:Site n→E)
    (ell:ℝ) (he:0<ell) (x:Position) :
    smoothStep n hn (periodicNativeStencil n hn d A v) ell he x=
      continuousStencil n d A (smoothStep n hn v ell he) x := by
  letI:=smoothingMeasure_probability ell he
  unfold smoothStep continuousStencil
  simp_rw [periodic_step_stencil,continuousStencil]
  have hi (k:I) : Integrable (fun w:Position=>periodicStep n hn v ((x+integerShift n (d k))+w)) (smoothingMeasure ell he) := by
    apply MemLp.integrable (q:=1) (by norm_num)
    exact MemLp.of_bound ((periodicStep_measurable n hn v).comp (continuous_const.add continuous_id).measurable).aestronglyMeasurable
      _ (Filter.Eventually.of_forall (fun _=>periodicStep_bound n hn v _))
  have heq (w:Position) (k:I) : x+w+integerShift n (d k)=x+integerShift n (d k)+w:=by abel
  simp_rw [heq]
  rw [integral_finset_sum _ (fun k _=>(A k).integrable_comp (hi k))]
  apply Finset.sum_congr rfl
  intro k hk
  exact (A k).integral_comp_comm (hi k)

end
end XuGap.NativeGridStencilCommute947
#print axioms XuGap.NativeGridStencilCommute947.periodicIndex_integerShift
#print axioms XuGap.NativeGridStencilCommute947.periodic_step_stencil
#print axioms XuGap.NativeGridStencilCommute947.smoothStep_stencil_commute
