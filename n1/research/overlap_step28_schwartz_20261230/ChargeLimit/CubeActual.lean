import ChargeLimit.CubeField

/-! Evaluation on the Grassmann observables of the article.
The full matrix includes the factor two from the two orientations. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}
variable {N : ℕ+}

lemma term_total (x : Lattice N) (U : GaugeField (N*2)) (c : Bool) (z y : ℂ)
    (μ : Fin 4) (a : Fin 2) :
    Clover.current z y x μ (idx c a) U = ∑ r, ∑ s, term x U c z y μ a r s := by
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases h : r = s
  · subst s
    simp [term,letter_zero]
  simp only [term,combo_entry _ _ _ h]

theorem actual (x : Lattice N) (U : GaugeField (N*2)) (c : Bool) (z y : ℂ)
    (μ : Fin 4) (a : Fin 2) :
    act (full c (combo c z y)) (data x U) (μ,a) =
      Clover.current z y x μ (idx c a) U := by
  rw [term_total,sum_pairs _ (fun _ => by simp [term,letter_zero])
    (term_symmetric x U c z y μ a),act,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [term,full,Matrix.smul_apply,pack_apply,smul_eq_mul,data,two_smul,add_smul,
    two_mul,Finset.sum_add_distrib]

theorem Equivariant.actual {Z : Normalizer} (h : Equivariant Z)
    (x : Lattice N) (U : GaugeField (N*2)) (c : Bool) (z y : ℂ)
    (μ : Fin 4) (a : Fin 2) :
    act (full c (combo c z y)) (act Z (data x U)) (μ,a) =
      Clover.current (z * scaleS c Z) (y * scaleT c Z) x μ (idx c a) U := by
  rw [act_mul,h.full_combo_mul,Cube.actual]

end ChargeLimit.Cube
