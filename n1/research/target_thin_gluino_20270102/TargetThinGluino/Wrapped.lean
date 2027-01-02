import TargetThinGluino.PhysicalRows

/-! The complete ordered spectator, with both seam parities and the original lattice spacing. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

def notSeen (X : RawArray p K Z) (m n : ℕ) (i : Component (K m n)) (w : Word X.R) : Prop :=
  ∀ e ∈ w, ∀ x : Lattice (K m n), ∀ b : Bool,
    wrapped (p m) b e.2 (position (p m / K m n) x) ≠ 0 →
      ∀ U, absent i (X.Φ m n e.1 x U)

theorem absent_of_weight {N : ℕ+} {i : Component N} {A : Grassmann N}
    {a : ℂ} (h : a ≠ 0 → absent i A) : absent i (a • A) := by
  by_cases he : a = 0
  · rw [he, zero_smul]
    exact absent_zero i
  · exact (h he).smul a

theorem absent_wrapped {i : Component (K m n)} {w : Word X.R}
    (h : notSeen X m n i w) (U : GaugeField (K m n * 2)) :
    absent i (insertion X m n w U) := by
  unfold insertion
  induction w with
  | nil => exact absent_one i
  | cons e w ih =>
    rw [List.map_cons, List.prod_cons]
    refine absent.mul (absent_sum _ fun x _ => absent.smul _ (absent.add ?_ ?_))
      (ih fun v hv => h v (List.mem_cons_of_mem _ hv))
    · exact absent_of_weight fun t => h e List.mem_cons_self x true t U
    · rw [X.parity]
      exact absent_of_weight fun t => (h e List.mem_cons_self x false t U).parity

theorem target_wrapped (X : RawArray p K Z) (m n : ℕ) (i : Component (K m n)) (w : Word X.R)
    (ht : ∀ e ∈ w, e.1 ∈ LinearMap.range X.b)
    (hf : ∀ e ∈ w, ∀ b, wrapped (p m) b e.2 (position (p m / K m n) i.1) = 0) :
    notSeen X m n i w := by
  intro e he x b g U
  obtain ⟨u, hu⟩ := ht e he
  rw [← hu]
  exact off_row X m n (x := x) (i := i) (fun eq => g (by rw [eq, hf e he b])) U u

end
end TargetThinGluino

#print axioms TargetThinGluino.notSeen
#print axioms TargetThinGluino.absent_of_weight
#print axioms TargetThinGluino.absent_wrapped
#print axioms TargetThinGluino.target_wrapped
