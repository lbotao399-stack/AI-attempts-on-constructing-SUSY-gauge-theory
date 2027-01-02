import TargetThinGluino.Paths
import TargetThinGluino.Deletion

/-! Uniform support for whole words on the original array. The radius does not depend on the sizes, fitted coefficients, gauge fields or seam crossings. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetBareDifferences TargetBareClover

variable {ι : Bare →ₗ[ℂ] X.R} {F : Seeds}

def reaches (X : RawArray p K Z) (r : ℕ) (v : X.R) : Prop :=
  ∀ m n (x : Lattice (K m n)) (i : Component (K m n)), r < distance i.1 x →
    ∀ U, absent i (X.Φ m n v x U)

theorem label_reach (a : IsBare X F ι) (h : localSpan F) (v : X.R) :
    ∃ r, reaches X r v := by
  obtain ⟨u,w,rfl⟩ := a.labels v
  obtain ⟨r,b⟩ := (h w).reach
  refine ⟨r, ?_⟩
  intro m n x i hx U
  have ne : x ≠ i.1 := by
    intro e
    have hz : distance i.1 x ≤ 0 := by
      apply Finset.sup_le
      intro j _
      simp [e]
    exact hx.not_ge (hz.trans (Nat.zero_le _))
  rw [map_add, Pi.add_apply, Pi.add_apply, a.field]
  exact (off_row X m n ne U u).add (b m n (K m n) x i hx U)

theorem word_reach (a : IsBare X F ι) (h : localSpan F) (w : Word X.R) :
    ∃ r, ∀ e ∈ w, reaches X r e.1 := by
  classical
  choose b k using label_reach a h
  refine ⟨w.toFinset.sup (fun e => b e.1), ?_⟩
  intro e he m n x i hd U
  exact k _ m n x i (lt_of_le_of_lt
    (Finset.le_sup (f := fun e : X.R × Test => b e.1) (List.mem_toFinset.mpr he)) hd) U

theorem word_exclusion {w : Word X.R} {r : ℕ}
    (hr : ∀ e ∈ w, reaches X r e.1) (i : Component (K m n)) {δ : ℝ}
    (hd : 0 < p m) (hf : ∀ e ∈ w, ∀ y ∈ tsupport e.2, ∀ μ, |y μ| < p m / 2)
    (hs : ∀ e ∈ w, ∀ y ∈ tsupport e.2, gap (p m) δ (position (p m / K m n) i.1) y)
    (hδ : p m / K m n * r < δ) :
    notSeen X m n i w := by
  intro e he x b hx
  apply hr e he
  have h₀ := physical_distance hd (hs e he _ (boxed _ hd x e.2 (hf e he) b hx))
  have ha : 0 < p m / K m n := by positivity
  exact_mod_cast (mul_lt_mul_iff_right₀ ha).mp (hδ.trans_le h₀)

end
end TargetThinGluino

#print axioms TargetThinGluino.reaches
#print axioms TargetThinGluino.label_reach
#print axioms TargetThinGluino.word_reach
#print axioms TargetThinGluino.word_exclusion
