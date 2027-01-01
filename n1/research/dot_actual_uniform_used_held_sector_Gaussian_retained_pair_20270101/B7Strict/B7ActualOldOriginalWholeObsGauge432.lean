import B7ActualOldOriginalObsRowProduct432
import B7ActualOldPhysicalOrderedWordGauge432
import B7ActualOldPhysicalColorGaugeOrthogonal432

/-! Physical site-color variable substitution on the actual free algebra Obs
intertwines the whole original Berezin functional, not just a single row. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open LatticeGap LatticeDag.Exchange XuGap.ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalColorGauge
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def obsGauge (g:Site n→SU2):Obs n→ₐ[ℂ] Obs n :=
  FreeAlgebra.lift ℂ (fun i=>LatticeGap.row (groupMatrix n 4 g i))

theorem obsGauge_row (g:Site n→SU2)(f:Slot n→ℂ):
    obsGauge g (LatticeGap.row f)=LatticeGap.row ((groupMatrix n 4 g)ᵀ*ᵥ f):=by
  classical
  unfold obsGauge
  simp only [LatticeGap.row,map_sum,map_smul,FreeAlgebra.lift_ι_apply]
  simp_rw [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Matrix.mulVec, dotProduct,Matrix.transpose_apply,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_comm]

theorem obsGauge_rows (g:Site n→SU2)(k:ℕ)(f:Fin k→Slot n→ℂ):
    obsGauge g (rows k f)=rows k (fun j=>(groupMatrix n 4 g)ᵀ*ᵥ f j):=by
  unfold rows
  rw [map_list_prod]
  simp [List.map_ofFn,Function.comp_def,obsGauge_row]

theorem row_basis (i:Slot n):
    LatticeGap.row (fun j=>if j=i then (1:ℂ) else 0)=FreeAlgebra.ι ℂ i:=by
  classical
  simp [LatticeGap.row,ite_smul]

theorem mon_eq_rows (l:List (Slot n)):
    mon l=rows l.length (fun j i=>if i=l.get j then 1 else 0):=by
  unfold rows mon
  congr 1
  simp_rw [row_basis]
  exact (List.ofFn_getElem_eq_map l (FreeAlgebra.ι ℂ)).symm

theorem berezinOf_rows_gauge (M:Op n)(g:Site n→SU2)(k:ℕ)(f:Fin k→Slot n→ℂ):
    berezinOf (groupMatrix n 4 g*M*(groupMatrix n 4 g)ᵀ) (rows k f)=
      berezinOf M (obsGauge g (rows k f)):=by
  rw [obsGauge_rows,berezinOf_rows,berezinOf_rows]
  have h:=actualPhysicalWordGauge n k g M (fun j=>(groupMatrix n 4 g)ᵀ*ᵥ f j)
  have hG:groupMatrix n 4 g*(groupMatrix n 4 g)ᵀ=1:=by
    rw [←groupMatrix_star_transpose,←groupMatrix_inv_star,groupMatrix_mul_inv]
  simp_rw [Matrix.mulVec_mulVec,hG,Matrix.one_mulVec] at h
  exact h

theorem actual_whole_berezin_gauge (M:Op n)(g:Site n→SU2)(O:Obs n):
    berezinOf (groupMatrix n 4 g*M*(groupMatrix n 4 g)ᵀ) O=
      berezinOf M (obsGauge g O):=by
  induction mem_mon O using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl⟩:=hx
    rw [mon_eq_rows]
    exact berezinOf_rows_gauge M g _ _
  | zero => simp
  | add x y hx hy h1 h2 => simp [h1,h2]
  | smul c x hx h1 => simp [h1]

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_whole_berezin_gauge
