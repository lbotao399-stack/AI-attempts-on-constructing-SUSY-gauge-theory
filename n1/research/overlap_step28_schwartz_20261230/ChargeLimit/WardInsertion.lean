import ChargeLimit.AverageShift

/-! The equations at finite continuum radii are operator identities on
the word domain. This step uses no vacuum uniqueness, spectrum condition
or interaction assumption. It lets the aggregate carry a Ward system
before choosing a sector. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical
open Moment
variable {T : QuantumTheory} {z y w : ℂ} {V : Kinematics T} {W : SectorBase T}

def LocalEquations (T : QuantumTheory) (z y w : ℂ) : Prop :=
  ∀ (n : ℕ) (f : Test), f ∈ supported n →
    ∀ s, Moment.operator n f z y w 1 s T = 0

theorem FiniteWard.residual_zero (h : FiniteWard V z y w)
    (n : ℕ) (f : Test) (hf : f ∈ supported n) (s : Slot)
    (u v : Word) (hu : CompactWord u) (hv : CompactWord v) :
    residual (vec V u) (vec V v) n f z y w 1 s = 0 := by
  cases s with
  | div α => exact h.conserved α f (supported.compact hf) u v hu hv
  | single α b => exact sub_eq_zero.mpr (h.bilinear n α b f hf u v hu hv)
  | mixed α β l =>
    rw [residual,one_mul]
    exact sub_eq_zero.mpr (h.mixed α β n l f hf u v hu hv)
  | pure α β l =>
    have he := h.zero α β n l f hf u v hu hv
    rw [drift_zero] at he
    exact he

theorem FiniteWard.equations (D : WordCore W) (h : FiniteWard (kinBase W) z y w) :
    LocalEquations T z y w := by
  intro n f hf s
  obtain ⟨_,_,ha⟩ := adjoint (operator_form n (supported.compact hf) z y w 1 s).degree
  apply compact_operator D (ha (kinBase W))
  intro u v hu hv
  change element (Moment.operator n f z y w 1 s T) (vec (kinBase W) u) (vec (kinBase W) v) = 0
  rw [← operator_value W _ _ _ (supported.compact hf)]
  exact h.residual_zero n f hf s u v hu hv

theorem LocalEquations.finite (W : SectorBase T) (hw : w ≠ 0)
    (ht : Cells.trace (kinBase W) z y = 0) (h : LocalEquations T z y w) :
    FiniteWard (kinBase W) z y w := by
  have hr (n : ℕ) (f : Test) (hf : f ∈ supported n) (s : Slot) (u v : Word) :
      residual (vec (kinBase W) u) (vec (kinBase W) v) n f z y w 1 s = 0 := by
    rw [operator_value W _ _ _ (supported.compact hf),h n f hf s]
    simp [element]
  refine ⟨hw,?_,ht,?_,?_,?_⟩
  · intro α f hf u v _ _
    obtain ⟨n,hn⟩ := supported.exists hf
    exact hr n f hn (.div α) u v
  · intro n α b f hf u v _ _
    exact sub_eq_zero.mp (hr n f hf (.single α b) u v)
  · intro α β n l f hf u v _ _
    have he := hr n f hf (.mixed α β l) u v
    rw [residual,one_mul] at he
    exact sub_eq_zero.mp he
  intro α β n l f hf u v _ _
  rw [drift_zero]
  exact hr n f hf (.pure α β l) u v

theorem insertion_iff (D : WordCore W) :
    WardData (kinBase W) z y w ↔
      w ≠ 0 ∧ Cells.trace (kinBase W) z y = 0 ∧ LocalEquations T z y w := by
  rw [← finite_ward_iff D]
  exact ⟨fun h => ⟨h.w_ne,h.trace,h.equations D⟩,fun h => h.2.2.finite W h.1 h.2.1⟩

end ChargeLimit.Physical
