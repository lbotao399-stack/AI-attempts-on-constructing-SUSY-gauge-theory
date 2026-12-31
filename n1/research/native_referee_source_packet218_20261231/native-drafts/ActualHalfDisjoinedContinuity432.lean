import ActualHalfDisjoinedAlgebraicCarrier432
import ActualPrePointHeat432

/-! Strong continuity of the actual selected smeared word shifts,
before defining point fields, spectrum or PointLimit. The actual
continuity operands are only two reflected matrix coefficients
on each fixed compact word, furnished by translated test
continuity of W. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex Filter
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {α : Type}

/-- Exact norm-square identity on the selected word Gram.
All three coefficients refer to the SAME normalized W. -/
theorem actualHalfShiftNormSquare
    (W : Word V→ℂ) (vec : Word V→H) (refl : Word V→Word V)
    (u v : Word V) (hu : HalfDisjoined u) (hv : HalfDisjoined v)
    (hGram : ∀ u v,HalfDisjoined u→HalfDisjoined v→⟪vec u,vec v⟫_ℂ=W (refl u++v)) :
    ‖vec u-vec v‖^2 = (W (refl u++u)).re -
      2*(W (refl u++v)).re + (W (refl v++v)).re := by
  rw [norm_sub_sq (𝕜:=ℂ),norm_sq_eq_re_inner,norm_sq_eq_re_inner,
    hGram _ _ hu hu,hGram _ _ hu hv,hGram _ _ hv hv]
  rfl

/-- Real test continuity gives actual strong norm convergence of
one strict HalfDisjoined word. No Hilbert completion needed here. -/
theorem actualHalfShiftWordTendsto
    (W : Word V→ℂ) (vec : Word V→H) (refl : Word V→Word V)
    (shift : α→Word V→Word V) (l : Filter α)
    (hGram : ∀ u v,HalfDisjoined u→HalfDisjoined v→⟪vec u,vec v⟫_ℂ=W (refl u++v))
    (w : Word V) (hw : HalfDisjoined w) (hShift : ∀ t,HalfDisjoined (shift t w))
    (diag : Tendsto (fun t=>W (refl (shift t w)++shift t w)) l (𝓝 (W (refl w++w))))
    (cross : Tendsto (fun t=>W (refl (shift t w)++w)) l (𝓝 (W (refl w++w)))) :
    Tendsto (fun t=>vec (shift t w)) l (𝓝 (vec w)) := by
  have hd := (Complex.continuous_re.tendsto _).comp diag
  have hc := (Complex.continuous_re.tendsto _).comp cross
  have h := (hd.sub (tendsto_const_nhds.mul hc)).add
    (tendsto_const_nhds : Tendsto (fun _ : α=>(W (refl w++w)).re) l
      (𝓝 (W (refl w++w)).re))
  have h0 : Tendsto (fun t=>‖vec (shift t w)-vec w‖^2) l (𝓝 (0:ℝ)) := by
    convert h using 1
    · funext t
      exact actualHalfShiftNormSquare W vec refl _ _ (hShift t) hw hGram
    · congr 1
      ring
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h0.sqrt

/-- Exact finite representative of every algebraic vector gives
strong convergence for the actual descended linear map family. -/
theorem actualHalfShiftCoreTendsto
    (W : Word V→ℂ) (vec : Word V→H) (refl : Word V→Word V)
    (shift : α→Word V→Word V) (T : α→H→ₗ[ℂ] H) (l : Filter α)
    (hGram : ∀ u v,HalfDisjoined u→HalfDisjoined v→⟪vec u,vec v⟫_ℂ=W (refl u++v))
    (hShift : ∀ t w,HalfDisjoined w→HalfDisjoined (shift t w))
    (hT : ∀ t w,HalfDisjoined w→T t (vec w)=vec (shift t w))
    (span : Function.Surjective
      (Finsupp.linearCombination ℂ (fun w : HalfDisjoinedWord (V:=V)=>vec w.val)))
    (diag : ∀ w,HalfDisjoined w→Tendsto (fun t=>W (refl (shift t w)++shift t w)) l (𝓝 (W (refl w++w))))
    (cross : ∀ w,HalfDisjoined w→Tendsto (fun t=>W (refl (shift t w)++w)) l (𝓝 (W (refl w++w)))) :
    ∀ ψ : H,Tendsto (fun t=>T t ψ) l (𝓝 ψ) := by
  intro ψ
  obtain ⟨m,c,w,hw,rfl⟩ := actualFiniteHalfDisjoinedRepresentation vec span ψ
  have hword (i : Fin m) : Tendsto (fun t=>vec (shift t (w i))) l (𝓝 (vec (w i))) :=
    actualHalfShiftWordTendsto W vec refl shift l hGram _ (hw i)
      (fun t=>hShift t _ (hw i)) (diag _ (hw i)) (cross _ (hw i))
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin m))
    (fun i _=>(tendsto_const_nhds : Tendsto (fun _ : α=>c i) l (𝓝 (c i))).smul (hword i))
  convert hsum using 1
  funext t
  simp only [map_sum,map_smul,hT _ _ (hw _)]

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfShiftNormSquare
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfShiftWordTendsto
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfShiftCoreTendsto
