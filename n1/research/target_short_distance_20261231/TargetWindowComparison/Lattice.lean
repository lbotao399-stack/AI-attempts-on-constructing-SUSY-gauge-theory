import TargetWindowComparison.Source

/-! Both limits in the native LatticeLimit, with the time factors removed only after the finite sum. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {m : ℕ} {R : ℝ} {f : Fin m → Test}

/-- All finite-cutoff parameters of the target. -/
structure Sequence where
  c : SU2 → ℝ
  N : ℕ → ℕ → ℕ+
  a : ℕ → ℕ → ℝ
  β : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → Matrix Field Field ℂ

def Sequence.converges (T : Sequence) (G : Points V) (j : Label →ₗ[ℂ] V) : Prop :=
  LatticeLimit G j T.c T.N T.a T.β T.Z

def Sequence.component (T : Sequence) (l : Fin m → Field) (f : Fin m → Test)
    (r : ℕ × ℕ) : ℂ :=
  latticeCorrelation (N := T.N r.1 r.2) (T.a r.1 r.2) (T.β r.1 r.2) T.c
    (T.Z r.1 r.2) l (Boundary.tensor f)

def Sequence.reading (T : Sequence) (x : Fin m → Label) (f : Fin m → Test)
    (r : ℕ × ℕ) : ℂ :=
  ∑ l : Fin m → Field, weightWord x l * T.component l f r

theorem iterated {U : ℕ → ℕ → ℂ} {v : ℕ → ℂ} {y : ℂ}
    (a : ∀ᶠ m in atTop, Tendsto (U m) atTop (𝓝 (v m)))
    (b : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun r : ℕ × ℕ => U r.1 r.2) stages (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε hp
  apply staged.mpr
  filter_upwards [a,Metric.tendsto_nhds.mp b _ (half_pos hp)] with m hm h
  filter_upwards [Metric.tendsto_nhds.mp hm _ (half_pos hp)] with n hn
  exact lt_of_le_of_lt (dist_triangle (U m n) (v m) y) (by linarith)

variable {T : Sequence}

theorem component_limit (L : T.converges G j) (h : Layout R f) (l : Fin m → Field) :
    Tendsto (T.component l f) stages (𝓝 ((∏ i, timeFactor (l i)) *
      value G (word (fun i => j (unit (l i))) f))) := by
  obtain ⟨S,p,q⟩ := L.converges
  have b := iterated (p m l _ (time_ordered h)) (q m l _ (time_ordered h))
  rw [value_word,← integral_const_mul]
  convert b using 2
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Boundary.tensor_apply,kernel]
  ring

theorem reading_limit (L : T.converges G j) (E : Away G) (h : Layout R f)
    (x : Fin m → Label) : Tendsto (T.reading x f) stages
      (𝓝 (value G (word (fun i => j (x i)) f))) := by
  rw [expand_value E h]
  apply tendsto_finsetSum
  intro l _
  have k := (tendsto_const_nhds (x := weightWord x l)).mul (component_limit L h l)
  rwa [← mul_assoc,undo] at k

end
end TargetReconstruction.ShortTest
