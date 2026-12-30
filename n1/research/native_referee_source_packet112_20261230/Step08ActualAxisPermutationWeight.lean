import Step08ActualAxisPermutationGeometry
import Step08ActualWilsonWeightReflection
namespace Paper
open Matrix Complex MeasureTheory
noncomputable section
variable {N : ℕ+}

/-- Positive stored links are truly permuted. No orientation-reversal
inversion is needed for an unsigned permutation of axes. -/
theorem actual_axis_permutation_Haar (e : Equiv.Perm (Fin 4)) :
    MeasurePreserving (permuteGauge e : GaugeField N→GaugeField N) (gaugeMeasure N) (gaugeMeasure N) := by
  classical
  let L := Lattice N×Fin 4
  let E : L ≃ L := permuteStoredLink e
  have hf : (permuteGauge e : GaugeField N→GaugeField N) =
      (MeasurableEquiv.piCongrLeft (fun _ : L=>SU2) E.symm : (L→SU2)→(L→SU2)) := by
    funext U p
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : L=>SU2) E.symm U (E p)
    rw [E.symm_apply_apply] at h
    exact h.symm
  rw [hf]
  exact measurePreserving_piCongrLeft (α:=fun _ : L=>SU2) (fun _=>haar) E.symm

/-- For an oriented face with axes ordered backwards, the unchanged
class cutoff and real trace give exactly the same scalar factor. -/
theorem actual_axis_swap_WilsonFactor (β : ℝ) {c : SU2→ℝ} (hc : IsCutoff c)
    (U : GaugeField N) (x : Lattice N) (i j : Fin 4) :
    singleWilsonFactor β c (plaquette U x j i)=singleWilsonFactor β c (plaquette U x i j) := by
  rw [actual_plaquette_swap_axes,singleWilsonFactor_inv β hc]

def orientedWilsonProduct (β : ℝ) (c : SU2→ℝ) (U : GaugeField N) : ℝ :=
  ∏ p : Lattice N × Fin 4 × Fin 4, if p.2.1≠p.2.2 then
    singleWilsonFactor β c (plaquette U p.1 p.2.1 p.2.2) else 1

/-- Counting both oriented faces squares the literal Wilson weight, including
all zero cutoff factors. Nonnegativity will remove the square. -/
theorem orientedWilsonProduct_eq_square (β : ℝ) {c : SU2→ℝ} (hc : IsCutoff c)
    (U : GaugeField N) : orientedWilsonProduct β c U=wilsonWeight β c U*wilsonWeight β c U := by
  let E : Equiv.Perm (Lattice N×Fin 4×Fin 4) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)
  have hs : wilsonWeight β c U =
      ∏ p : Lattice N×Fin 4×Fin 4, if p.2.2 < p.2.1 then
        singleWilsonFactor β c (plaquette U p.1 p.2.1 p.2.2) else 1 := by
    unfold wilsonWeight
    apply Fintype.prod_equiv E
    rintro ⟨x,i,j⟩
    change (if i < j then singleWilsonFactor β c (plaquette U x i j) else 1)=
      (if i < j then singleWilsonFactor β c (plaquette U x j i) else 1)
    rw [actual_axis_swap_WilsonFactor β hc U x i j]
  nth_rw 2 [hs]
  unfold orientedWilsonProduct wilsonWeight
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  rintro ⟨x,i,j⟩ hx
  change (if i≠j then singleWilsonFactor β c (plaquette U x i j) else 1)=
    (if i < j then singleWilsonFactor β c (plaquette U x i j) else 1)*
    (if j < i then singleWilsonFactor β c (plaquette U x i j) else 1)
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.ne,not_lt_of_ge h.le]
  · subst j; simp
  · simp [h,h.ne.symm,not_lt_of_ge h.le]

theorem wilsonWeight_actual_nonneg (β : ℝ) {c : SU2→ℝ} (hc : IsCutoff c)
    (U : GaugeField N) : 0≤wilsonWeight β c U := by
  unfold wilsonWeight
  apply Finset.prod_nonneg
  intro p hp
  split_ifs
  · exact mul_nonneg (Real.exp_nonneg _) (hc.nonneg _)
  · exact zero_le_one

/-- All oriented faces are permuted bijectively; passing via the square
handles arbitrary permutations reversing the order of two positive axes. -/
theorem actual_axis_permutation_wilsonWeight (e : Equiv.Perm (Fin 4)) (β : ℝ)
    {c : SU2→ℝ} (hc : IsCutoff c) (U : GaugeField N) :
    wilsonWeight β c (permuteGauge e U)=wilsonWeight β c U := by
  let E : Equiv.Perm (Lattice N×Fin 4×Fin 4) :=
    Equiv.prodCongr (permuteSiteEquiv e) (Equiv.prodCongr e e)
  have ho : orientedWilsonProduct β c (permuteGauge e U)=orientedWilsonProduct β c U := by
    unfold orientedWilsonProduct
    apply Fintype.prod_equiv E
    rintro ⟨x,i,j⟩
    change (if i≠j then singleWilsonFactor β c (plaquette (permuteGauge e U) x i j) else 1)=
      (if e i≠e j then singleWilsonFactor β c (plaquette U (permuteSite e x) (e i) (e j)) else 1)
    simp [actual_plaquette_permutation,e.injective.ne_iff]
  rw [orientedWilsonProduct_eq_square β hc,orientedWilsonProduct_eq_square β hc] at ho
  exact (mul_self_inj_of_nonneg (wilsonWeight_actual_nonneg β hc _) (wilsonWeight_actual_nonneg β hc _)).mp ho

#print axioms actual_axis_permutation_Haar
#print axioms actual_axis_swap_WilsonFactor
#print axioms orientedWilsonProduct_eq_square
#print axioms actual_axis_permutation_wilsonWeight
end
end Paper
