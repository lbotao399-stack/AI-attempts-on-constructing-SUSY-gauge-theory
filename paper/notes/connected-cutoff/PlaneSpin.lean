import ThermalReading

/-! # Spin cancellation on either side of the time reflection plane

The compression acts on sites and leaves every spin multiplet intact.
Each Wilson summand therefore retains the spin symmetry that reverses
the sign of its graded trace.
-/

namespace Paper.Reflection
open Matrix YM.CF.Fock
noncomputable section
variable {N : ℕ+}

def timeSide (N : ℕ+) : Finset (Component N) :=
  Finset.univ.filter fun p : Component N => (p.1 3).val < N.val / 2

@[simp] theorem mem_timeSide (p : Component N) :
    p ∈ timeSide N ↔ (p.1 3).val < N.val / 2 := by
  simp [timeSide]

/-- Reflection exchanges the two halves independently of the spin and colour
indices, including the two time slices adjacent to each reflection plane. -/
theorem mem_timeSide_mirror (hN : Even N.val) (x : Lattice N) (a b : Fin 4 × Fin 3) :
    (coarseMirror x, a) ∈ timeSide N ↔ (x, b) ∉ timeSide N := by
  simp only [mem_timeSide, coarseMirror_val]
  obtain ⟨n, hn⟩ := hN
  have hx := ZMod.val_lt (x 3)
  omega

theorem timeSide_mirror_iff (hN : Even N.val) (p q : Component N)
    (h : q.1 = coarseMirror p.1) : q ∈ timeSide N ↔ p ∉ timeSide N := by
  obtain ⟨y, a⟩ := q
  change y = coarseMirror p.1 at h
  subst y
  exact mem_timeSide_mirror hN p.1 a p.2

theorem cutM_time_commute (S : Finset (Component N))
    (hs : ∀ p q : Component N, p.1 3 = q.1 3 → (p ∈ S ↔ q ∈ S))
    (A : Matrix (Fin 4) (Fin 4) ℂ) :
    Commute (cutM S) (onSpin A) := by
  show cutM S * onSpin A = onSpin A * cutM S
  apply Matrix.ext
  intro p q
  rw [cutM, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : p.1 = q.1
  · simp only [hs p q (congrFun h 3)]
    exact mul_comm _ _
  · simp [onSpin, h]

theorem timeSide_commute (N : ℕ+) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    Commute (cutM (timeSide N)) (onSpin A) := by
  apply cutM_time_commute
  intro p q h
  rw [mem_timeSide, mem_timeSide, h]

/-- No regularity, evenness or non-wrapping hypothesis on the gauge field or lattice
is needed for cancellation of the compressed trace. -/
theorem wilson_trace_spin_compression (cut : Lattice N) (U : GaugeField N)
    (P : FieldOp N) (hp : ∀ A : Matrix (Fin 4) (Fin 4) ℂ, Commute P (onSpin A)) :
    trace (P * hermitianWilson cut U * P) = 0 := by
  have hz (i : Fin 4) (W : FieldOp N) (hw : Commute (onSpin (gamma i)) W) :
      trace (P * (onSpin gammaFive * W) * P) = 0 := by
    rw [← mul_assoc P (onSpin gammaFive) W, (hp gammaFive).eq,
      mul_assoc _ P W, mul_assoc]
    have hi := (hp (gamma i)).symm
    exact Occupied.graded_trace_zero i _ ((hi.mul_right hw).mul_right hi)
  have hc : trace (P * (onSpin gammaFive * (-1 : FieldOp N)) * P) = 0 :=
    hz 0 _ (Commute.one_right _).neg_right
  rw [hermitianWilson, wilson, mul_add, Finset.mul_sum, mul_add, Finset.mul_sum,
    add_mul, Finset.sum_mul, trace_add, trace_sum, hc, zero_add]
  refine Finset.sum_eq_zero fun i _ => hz i _ ?_
  have hf : Commute (onSpin (gamma i)) (hopping cut U i) :=
    spin_hop cut U (gamma i) i
  have hb : Commute (onSpin (gamma i)) (star (hopping cut U i)) :=
    spin_hop_star cut U (gamma i) i
  exact ((Commute.one_right _).sub_right ((hf.add_right hb).smul_right (1/2:ℝ))).add_right
    ((Commute.refl _).mul_right ((hf.sub_right hb).smul_right (1/2:ℝ)))

theorem wilson_trace_time_cut (cut : Lattice N) (U : GaugeField N)
    (S : Finset (Component N))
    (hs : ∀ p q : Component N, p.1 3 = q.1 3 → (p ∈ S ↔ q ∈ S)) :
    trace (cutM S * hermitianWilson cut U * cutM S) = 0 :=
  wilson_trace_spin_compression cut U _ (cutM_time_commute S hs)

theorem wilson_trace_timeSide (cut : Lattice N) (U : GaugeField N) :
    trace (cutM (timeSide N) * hermitianWilson cut U * cutM (timeSide N)) = 0 :=
  wilson_trace_spin_compression cut U _ (timeSide_commute N)

end
end Paper.Reflection
