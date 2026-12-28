import XuGap.NativeMagneticChartCoeff947
import XuGap.MagneticMeasureBounds947
import XuGap.NativeGridChargedGram947
import XuGap.NativeGridTaylorEnergy947
import XuGap.NativeGridMollifierError947
namespace XuGap.NativeMagneticGridReassemble947
noncomputable section
open MeasureTheory Set
open scoped BigOperators Matrix
open XuGap.NativeGridCells947 XuGap.NativeGridStep947 XuGap.NativeGridShift947
open XuGap.NativeGridMollifier947 XuGap.NativeGridTaylorEnergy947 XuGap.NativeGridMollifierError947
open XuGap.NativeChartProduct947 XuGap.NativeChartPartition947 XuGap.NativeMagneticChart947 XuGap.NativeMagneticChartCoeff947
open XuGap.MagneticSpin947 XuGap.MagneticPhysicalSeam947

local instance : MeasurableSpace Spin := borel Spin
local instance : BorelSpace Spin := ⟨rfl⟩

def localGrid (m l n:ℕ) (v:Site n→Spin) (c:Chart) (j:Site n):Spin :=
  star (chartCoeff m l c (corner n j)) • v j

def smoothReassemble (m l n:ℕ) (hn:0<n) (v:Site n→Spin) (ell:ℝ) (he:0<ell) (x:Position):Spin :=
  ∑ c:Chart,chartCoeff m l c x • smoothStep n hn (localGrid m l n v c) ell he x

theorem sample_reassemble (m l n:ℕ) (v:Site n→Spin) (j:Site n):
    (∑ c:Chart,chartCoeff m l c (corner n j) • localGrid m l n v c j)=v j:=by
  unfold localGrid
  simp_rw [smul_smul]
  have hh' (z:ℂ):z*star z=((‖z‖^2:ℝ):ℂ):=by
    change z * (starRingEnd ℂ) z = _
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp_rw [hh']
  rw [←Finset.sum_smul]
  have h:=chartCoeff_square m l (corner n j)
  have hh: (∑ c:Chart, ((‖chartCoeff m l c (corner n j)‖^2:ℝ):ℂ))=1 := by exact_mod_cast h
  rw [hh,one_smul]

theorem localGrid_mass (m l n:ℕ) (v:Site n→Spin) (j:Site n):
    ∑ c:Chart,‖localGrid m l n v c j‖^2=‖v j‖^2:=by
  unfold localGrid
  simp_rw [norm_smul,norm_star,mul_pow]
  rw [←Finset.sum_mul,chartCoeff_square,one_mul]

theorem smoothReassemble_smooth (m l n:ℕ) (hn:0<n) (v:Site n→Spin) (ell:ℝ) (he:0<ell):
    ContDiff ℝ 2 (smoothReassemble m l n hn v ell he):=by
  unfold smoothReassemble
  apply ContDiff.sum
  intro c _
  let B : ℂ→L[ℝ](Spin→L[ℝ]Spin):=(ContinuousLinearMap.lsmul ℂ ℂ : ℂ→L[ℂ]Spin→L[ℂ]Spin).bilinearRestrictScalars ℝ
  exact (B.contDiff.comp (chartCoeff_contDiff m l c 2)).clm_apply (smoothStep_contDiff n hn (localGrid m l n v c) ell he)

theorem smoothReassemble_seam (m l n:ℕ) (hn:0<n) (v:Site n→Spin) (ell:ℝ) (he:0<ell)
    (j:Fin 4) (x:Position):
    smoothReassemble m l n hn v ell he (shiftCoord j 1 x)=phase m l j x • smoothReassemble m l n hn v ell he x:=by
  unfold smoothReassemble chartCoeff
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [chartCutoff_unit_period,chartTransition_shift,smoothStep_periodic]
  simp only [smul_smul]
  congr 1
  ring

theorem sum_smul_norm_sq (a:Chart→ℂ) (b:Chart→Spin):
    ‖∑ c:Chart,a c • b c‖^2≤(∑ c:Chart,‖a c‖^2)*(∑ c:Chart,‖b c‖^2):=by
  have h:=norm_sum_le (Finset.univ:Finset Chart) (fun c=>a c • b c)
  have hh:=pow_le_pow_left₀ (norm_nonneg _) h 2
  simp_rw [norm_smul] at hh
  exact hh.trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem reassembly_cell_error (m l n:ℕ) (hn:0<n) (v:Site n→Spin) (ell:ℝ) (he:0<ell)
    (L:ℝ) (hL:0≤L)
    (hLip:∀ c x y,x∈closedUnitCube→y∈closedUnitCube→‖chartCoeff m l c x-chartCoeff m l c y‖≤L*‖x-y‖)
    (j:Site n) (x:Position) (hx:x∈gridCell n j):
    ‖smoothReassemble m l n hn v ell he x-v j‖^2≤
      2*(∑ c:Chart,‖smoothStep n hn (localGrid m l n v c) ell he x-localGrid m l n v c j‖^2)+
      2*(Fintype.card Chart:ℝ)*(L/(n:ℝ))^2*‖v j‖^2:=by
  let a:=fun c:Chart=>chartCoeff m l c x
  let a0:=fun c:Chart=>chartCoeff m l c (corner n j)
  let b:=fun c:Chart=>localGrid m l n v c j
  let w:=fun c:Chart=>smoothStep n hn (localGrid m l n v c) ell he x
  have heq:smoothReassemble m l n hn v ell he x-v j=
      (∑ c:Chart,a c • (w c-b c))+(∑ c:Chart,(a c-a0 c) • b c):=by
    simp_rw [smul_sub,sub_smul]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    change (∑ c:Chart,a c • w c)-v j=_
    rw [show (∑ c:Chart,a0 c • b c)=v j from sample_reassemble m l n v j]
    abel
  rw [heq]
  have ha:=sum_smul_norm_sq a (fun c=>w c-b c)
  have hb:=sum_smul_norm_sq (fun c=>a c-a0 c) b
  rw [show ∑ c:Chart,‖a c‖^2=1 from chartCoeff_square m l x,one_mul] at ha
  rw [show ∑ c:Chart,‖b c‖^2=‖v j‖^2 from localGrid_mass m l n v j] at hb
  have hm : (∑ c:Chart,‖a c-a0 c‖^2)≤(Fintype.card Chart:ℝ)*(L/(n:ℝ))^2:=by
    have hxc : x∈closedUnitCube := by
      intro i hi
      have h:= (mem_univ_pi.mp (gridCell_subset n hn j hx)) i
      exact ⟨h.1,h.2.le⟩
    have hyc : corner n j∈closedUnitCube:=by
      intro i hi
      have h:= (mem_univ_pi.mp (gridCell_subset n hn j (corner_mem_cell n hn j))) i
      exact ⟨h.1,h.2.le⟩
    calc
      _≤∑ c:Chart,(L/(n:ℝ))^2:=by
        apply Finset.sum_le_sum
        intro c _
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        exact (hLip c x (corner n j) hxc hyc).trans (by rw [div_eq_mul_inv]; simpa [one_div] using mul_le_mul_of_nonneg_left (gridCell_corner_distance n hn j x hx) hL)
      _=_:=by simp
  have hb':‖∑ c:Chart,(a c-a0 c) • b c‖^2≤(Fintype.card Chart:ℝ)*(L/(n:ℝ))^2*‖v j‖^2:=
    hb.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  have ht:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (∑ c:Chart,a c • (w c-b c)) (∑ c:Chart,(a c-a0 c) • b c)) 2
  refine ht.trans ?_
  nlinarith [sq_nonneg (‖∑ c:Chart,a c • (w c-b c)‖-‖∑ c:Chart,(a c-a0 c) • b c‖)]
end
end XuGap.NativeMagneticGridReassemble947
#print axioms XuGap.NativeMagneticGridReassemble947.sample_reassemble
#print axioms XuGap.NativeMagneticGridReassemble947.localGrid_mass
#print axioms XuGap.NativeMagneticGridReassemble947.smoothReassemble_smooth
#print axioms XuGap.NativeMagneticGridReassemble947.smoothReassemble_seam
#print axioms XuGap.NativeMagneticGridReassemble947.sum_smul_norm_sq
#print axioms XuGap.NativeMagneticGridReassemble947.reassembly_cell_error
