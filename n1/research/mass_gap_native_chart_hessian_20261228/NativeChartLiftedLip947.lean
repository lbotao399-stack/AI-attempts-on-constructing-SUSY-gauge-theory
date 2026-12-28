import XuGap.NativeChartSample947
namespace XuGap.NativeChartLiftedLip947
noncomputable section
open scoped BigOperators
open XuGap.NativeGridCells947 XuGap.NativeChartProduct947 XuGap.NativeChartLip947 XuGap.NativeChartSample947

/-- The exact same physical periodic scalar cutoff is Lipschitz
against every chosen lifted path endpoint, including winding paths. -/
theorem lifted_cutoff_lipschitz : ∃ L:ℝ,0≤L ∧ ∀ (c:Chart) (x y:Position) (m:Fin 4→ℤ),
    |chartCutoff c x-chartCutoff c y|≤L*‖x-(fun i=>y i+(m i:ℝ))‖ := by
  obtain ⟨L,hL,hLip⟩:=chartCutoff_global_lipschitz
  exact ⟨L,hL,fun c x y m=>by simpa only [chartCutoff_integer_period] using hLip c x (fun i=>y i+(m i:ℝ))⟩

theorem sampled_lifted_cutoff_lipschitz : ∃ L:ℝ,0≤L ∧ ∀ (n:ℕ) (_hn:0<n) (c:Chart)
    (x y:Site n) (r:Fin 4→ℤ) (m:Fin 4→ℤ),
    (∀ i, (x i).val+(0:ℤ)= (y i).val+(m i)*(n:ℤ)+r i) →
    |sampledChartCutoff n c x-sampledChartCutoff n c y|≤L/(n:ℝ)*‖fun i=>(r i:ℝ)‖ := by
  obtain ⟨L,hL,hLip⟩:=lifted_cutoff_lipschitz
  refine ⟨L,hL,?_⟩
  intro n hn c x y r m hr
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  have heq : corner n x-(fun i=>corner n y i+(m i:ℝ)) = (n:ℝ)⁻¹ • (fun i=>(r i:ℝ)):=by
    funext i
    have hri : ((x i).val:ℝ)=((y i).val:ℝ)+(m i:ℝ)*(n:ℝ)+(r i:ℝ):=by exact_mod_cast (show ((x i).val:ℤ)=_ by simpa using hr i)
    simp only [corner,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    linarith
  have h:=hLip c (corner n x) (corner n y) m
  rw [heq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn'.le),←mul_assoc,←div_eq_mul_inv] at h
  exact h

end
end XuGap.NativeChartLiftedLip947
#print axioms XuGap.NativeChartLiftedLip947.lifted_cutoff_lipschitz
#print axioms XuGap.NativeChartLiftedLip947.sampled_lifted_cutoff_lipschitz
