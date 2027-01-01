import ActualSlabQuotientCarrier432
import TargetReconstruction.Statements.RotationFromStress

/-! Exact selected reflection Gram → finite target form, positive,
large-time bound and two-sided energy form. The actual local slab
operator norm is supplied by the preceding dyadic word source,
not by assuming a Wightman carrier. -/
namespace TargetReconstruction.Reconstruction.ActualSelected
open Paper Complex Filter
open scoped Topology BigOperators InnerProductSpace ComplexConjugate SchwartzMap
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {o : Ops V} {G : Points V}

/-- Actual selected OS read on finite words. Every reflected
pair is the literal integrated same G; no distinct norm fit. -/
structure ActualSelectedGram (o : Ops V) (G : Points V)
    (vec : Word V→H) : Prop where
  pair : ∀ w u w', Past w → Past u → Reflected o w w' →
    ⟪vec w,vec u⟫_ℂ=value G (w'++u)
  earlier : ∀ t≥0, ∀ w u, Past w → Earlier t w u →
    Past u ∧ ‖vec u‖≤‖vec w‖

/-- Finite physical form is exactly one actual Hilbert pairing. -/
theorem actualSelectedForm (vec : Word V→H)
    (h : ActualSelectedGram o G vec) {n m : ℕ}
    (c : Fin n→ℂ) (d : Fin m→ℂ)
    (w w' : Fin n→Word V) (u : Fin m→Word V)
    (hw : ∀ i,Past (w i)) (hu : ∀ j,Past (u j))
    (hr : ∀ i,Reflected o (w i) (w' i)) :
    form G c d w' u =
      ⟪∑ i,c i•vec (w i),∑ j,d j•vec (u j)⟫_ℂ := by
  unfold form
  simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  rw [h.pair _ _ _ (hw i) (hu j) (hr i)]
  ring

theorem actualSelectedPositive (vec : Word V→H)
    (h : ActualSelectedGram o G vec) :
    ∀ n (c : Fin n→ℂ) (w w' : Fin n→Word V), (∀ i,Past (w i)) →
      (∀ i,Reflected o (w i) (w' i)) → 0≤(form G c c w' w).re := by
  intro n c w w' hw hr
  rw [actualSelectedForm vec h c c w w' w hw hw hr,←norm_sq_eq_re_inner]
  exact sq_nonneg _

/-- Literal target Earlier is the actual selected heat contraction.
Thus large-time form bound is already paid on the physical carrier. -/
theorem actualSelectedBounded (vec : Word V→H)
    (h : ActualSelectedGram o G vec) :
    ∀ (w w' : Word V) (wt : ℝ→Word V), Past w → Reflected o w w' →
      (∀ t≥0,Earlier t w (wt t)) →
      ∃ C : ℝ,∀ t≥0,‖value G (w'++wt t)‖≤C := by
  intro w w' wt hw hr ht
  refine ⟨‖vec w‖^2,?_⟩
  intro t hp
  obtain ⟨hPast,hcontr⟩ := h.earlier t hp w (wt t) hw (ht t hp)
  rw [←h.pair w (wt t) w' hw hPast hr]
  calc
    _ ≤ ‖vec w‖*‖vec (wt t)‖ := norm_inner_le_norm _ _
    _ ≤ ‖vec w‖*‖vec w‖ := mul_le_mul_of_nonneg_left hcontr (norm_nonneg _)
    _ = _ := by ring

/-- Direct finite matrix-element bound for one actual bounded
slab insertion between two actual shifted words. Exact finite
coefficient sum, no change to the selected normalization. -/
theorem actualSelectedEnergyForm (vec : Word V→H)
    (h : ActualSelectedGram o G vec) (A : H→ₗ[ℂ] H)
    (D : ℝ) (hD : 0≤D) (normA : ∀ ψ,‖A ψ‖≤D*‖ψ‖)
    (v : V) (f : Test)
    {n m : ℕ} (c : Fin n→ℂ) (d : Fin m→ℂ)
    (w w' e : Fin n→Word V) (u u' e' : Fin m→Word V)
    (hw : ∀ i,Past (w i)) (hrw : ∀ i,Reflected o (w i) (w' i))
    (hu : ∀ j,Past (u j)) (hru : ∀ j,Reflected o (u j) (u' j))
    (hrow : ∀ i j, value G (e i++(v,f)::e' j)=⟪vec (w i),A (vec (u j))⟫_ℂ) :
    ‖form G c d e (fun j=>(v,f)::e' j)‖ ≤
      D*√(form G c c w' w).re*√(form G d d u' u).re := by
  let W := ∑ i,c i•vec (w i)
  let U := ∑ j,d j•vec (u j)
  have hp : form G c d e (fun j=>(v,f)::e' j)=⟪W,A U⟫_ℂ := by
    unfold form
    simp only [W,U,map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right]
    refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
    rw [hrow]
    ring
  have hW : (form G c c w' w).re=‖W‖^2 := by
    rw [actualSelectedForm vec h c c w w' w hw hw hrw]
    exact (norm_sq_eq_re_inner W).symm
  have hU : (form G d d u' u).re=‖U‖^2 := by
    rw [actualSelectedForm vec h d d u u' u hu hu hru]
    exact (norm_sq_eq_re_inner U).symm
  rw [hp,hW,hU,Real.sqrt_sq (norm_nonneg W),Real.sqrt_sq (norm_nonneg U)]
  calc
    _ ≤ ‖W‖*‖A U‖ := norm_inner_le_norm _ _
    _ ≤ ‖W‖*(D*‖U‖) := mul_le_mul_of_nonneg_left (normA U) (norm_nonneg _)
    _ = _ := by ring

/-- Literal Euclidean.bound / RightAngles.bound, from the actual
selected-word slab insertion family with norm obtained by the
actual dyadic many-word source. These are the exact target
Earlier/Reflected and Schwartz factors. -/
theorem actualSelectedEnergyBound (vec : Word V→H)
    (h : ActualSelectedGram o G vec)
    (source : ∀ v : V, ∃ (N : ℕ) (C : ℝ) (s : Finset (ℕ×ℕ)),
      0≤C ∧ ∀ ε,0<ε→ε≤1→∀ f : Test,HasCompactSupport f →
      (∀ x∈tsupport f,|x 3|≤ε/2) →
      ∃ A : H→ₗ[ℂ] H,
        (∀ ψ,‖A ψ‖≤(C/ε^N*s.sup (schwartzSeminormFamily ℂ Space ℂ) f)*‖ψ‖) ∧
        ∀ w w' e u u' e' : Word V,
          Past w → Reflected o w w' →
          (∃ l,Earlier ε w l ∧ Reflected o l e) →
          Past u → Reflected o u u' → Earlier ε u e' →
          value G (e++(v,f)::e')=⟪vec w,A (vec u)⟫_ℂ) :
    ∀ v, ∃ (N : ℕ) (C : ℝ) (s : Finset (ℕ×ℕ)),∀ ε,0<ε→ε≤1→∀ f : Test,
      HasCompactSupport f → (∀ x∈tsupport f,|x 3|≤ε/2) →
      ∀ n m (c : Fin n→ℂ) (d : Fin m→ℂ)
        (w w' e : Fin n→Word V) (u u' e' : Fin m→Word V),
        (∀ i,Past (w i) ∧ Reflected o (w i) (w' i) ∧
          ∃ l,Earlier ε (w i) l ∧ Reflected o l (e i)) →
        (∀ j,Past (u j) ∧ Reflected o (u j) (u' j) ∧ Earlier ε (u j) (e' j)) →
        ‖form G c d e (fun j=>(v,f)::e' j)‖≤
          C/ε^N*s.sup (schwartzSeminormFamily ℂ Space ℂ) f *
           √(form G c c w' w).re * √(form G d d u' u).re := by
  intro v
  obtain ⟨N,C,s,hC,hv⟩ := source v
  refine ⟨N,C,s,?_⟩
  intro ε hε hε' f hf hslab n m c d w w' e u u' e' hw hu
  obtain ⟨A,hnorm,hrow⟩ := hv ε hε hε' f hf hslab
  exact actualSelectedEnergyForm vec h A _ (by positivity) hnorm v f c d w w' e u u' e'
    (fun i=>(hw i).1) (fun i=>(hw i).2.1)
    (fun j=>(hu j).1) (fun j=>(hu j).2.1)
    (fun i j=>hrow _ _ _ _ _ _ (hw i).1 (hw i).2.1 (hw i).2.2
      (hu j).1 (hu j).2.1 (hu j).2.2)

end
end TargetReconstruction.Reconstruction.ActualSelected
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualSelectedPositive
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualSelectedBounded
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualSelectedEnergyBound
