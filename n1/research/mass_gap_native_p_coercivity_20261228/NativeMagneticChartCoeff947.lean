import XuGap.NativeMagneticChartSmooth947
namespace XuGap.NativeMagneticChartCoeff947
noncomputable section
open Set Real
open scoped BigOperators
open XuGap.NativeGridCells947 XuGap.NativeChartPartition947 XuGap.NativeChartProduct947
open XuGap.NativeChartSample947 XuGap.NativeMagneticChart947 XuGap.NativeMagneticChartSmooth947 XuGap.MagneticSpin947

def chartCoeff (m n:ℕ) (c:Chart) (x:Position):ℂ :=
  (chartCutoff c x:ℂ)*chartTransition m n c x

theorem chartCoeff_norm (m n:ℕ) (c:Chart) (x:Position):
    ‖chartCoeff m n c x‖=|chartCutoff c x|:=by
  unfold chartCoeff
  rw [norm_mul,Complex.norm_real,chartTransition_norm,mul_one,Real.norm_eq_abs]

theorem chartCoeff_square (m n:ℕ) (x:Position):
    ∑ c:Chart,‖chartCoeff m n c x‖^2=1:=by
  simp_rw [chartCoeff_norm,sq_abs]
  exact chartCutoff_square_partition x

theorem chartCoeff_contDiff (m n:ℕ) (c:Chart) (k:ℕ∞):
    ContDiff ℝ k (chartCoeff m n c):=by
  let v:Spin:=!₂[1,0,0,0]
  let P:Spin→L[ℝ]ℂ:=(PiLp.proj (𝕜:=ℂ) 2 (fun _:Fin 4=>ℂ) 0).restrictScalars ℝ
  have h := P.contDiff.comp (chargedChartTerm_contDiff m n c (fun _=>v) k contDiff_const)
  have he : (P ∘ chargedChartTerm m n c (fun _=>v))=chartCoeff m n c:=by
    funext x
    simp [P,chargedChartTerm,v,chartCoeff,smul_smul]
  rw [he] at h
  exact h

def closedUnitCube : Set Position:=Set.univ.pi (fun _:Fin 4=>Set.Icc (0:ℝ) 1)

theorem closedUnitCube_compact : IsCompact closedUnitCube:=isCompact_univ_pi (fun _=>isCompact_Icc)

theorem closedUnitCube_convex : Convex ℝ closedUnitCube:=by
  unfold closedUnitCube
  exact convex_pi (fun _ _=>convex_Icc _ _)

theorem chartCoeff_local_lipschitz (m n:ℕ) (c:Chart):
    ∃ L:ℝ,0≤L ∧ ∀ x∈closedUnitCube,∀ y∈closedUnitCube,
      ‖chartCoeff m n c x-chartCoeff m n c y‖≤L*‖x-y‖:=by
  have hc:=chartCoeff_contDiff m n c 1
  have hd:= ((hc.fderiv_right (by norm_num : 0+1≤(1:WithTop ℕ∞))).continuous)
  obtain ⟨B,hB⟩:=closedUnitCube_compact.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro x hx y hy
  exact closedUnitCube_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>hc.differentiable (by norm_num) z)
    (fun z hz=>(hB z hz).trans (le_max_left _ _)) hy hx

theorem chartCoeff_xy_lipschitz (m n:ℕ):
    ∃ L:ℝ,0≤L ∧ ∀ c x y,x∈closedUnitCube→y∈closedUnitCube→
      ‖chartCoeff m n c x-chartCoeff m n c y‖≤L*‖x-y‖:=by
  classical
  choose L hL hLip using chartCoeff_local_lipschitz m n
  refine ⟨∑ c:Chart,L c,Finset.sum_nonneg (fun c _=>hL c),?_⟩
  intro c x y hx hy
  exact (hLip c x hx y hy).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun b _=>hL b) (Finset.mem_univ c)) (norm_nonneg _))

end
end XuGap.NativeMagneticChartCoeff947
#print axioms XuGap.NativeMagneticChartCoeff947.chartCoeff_norm
#print axioms XuGap.NativeMagneticChartCoeff947.chartCoeff_square
#print axioms XuGap.NativeMagneticChartCoeff947.chartCoeff_contDiff
#print axioms XuGap.NativeMagneticChartCoeff947.closedUnitCube_compact
#print axioms XuGap.NativeMagneticChartCoeff947.closedUnitCube_convex
#print axioms XuGap.NativeMagneticChartCoeff947.chartCoeff_local_lipschitz
#print axioms XuGap.NativeMagneticChartCoeff947.chartCoeff_xy_lipschitz
