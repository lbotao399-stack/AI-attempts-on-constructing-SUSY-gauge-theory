import TargetBareTransport.Telescope

/-! All mixed words are bounded once the pure polynomial values are bounded and the one-slot test holds. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
variable {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {ref : (Field → ℂ) →ₗ[ℂ] Bare}
  {φ ψ : ℕ → ℕ} {S : ℕ → Word Y.R → ℂ} {W : Word Y.R → ℂ}

def bareBound (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) : Prop :=
  ∀ m (w : Word Bare), Separate (p m) w → ∃ C : ℝ, ∀ᶠ n in atTop,
    ‖bareValue (p m) (β m n) c (N m n) (mix m n) w‖ ≤ C

theorem difference (h : IsBare X mix ι) (hc : IsCutoff c)
    (s : slotTest X ι c β ref) (m : ℕ) (w : Word Input) (sep : Separate (p m) w) :
    Tendsto (fun n => X.value c β m n (words (evaluate X ι) w) -
      bareValue (p m) (β m n) c (N m n) (mix m n) (words (replace ref) w)) atTop (𝓝 0) := by
  have z := telescope hc s m [] w (by rw [List.nil_append]; exact (separate _).mpr sep)
  simp only [List.nil_append] at z
  simp only [← polynomials h c β m,words,List.map_map]
  exact z

theorem bounded_of_marked (h : IsBare X mix ι) (hc : IsCutoff c)
    (b : bareBound p N c β mix) (s : marked p N c β Z mix ref) : X.Bounded c β := by
  obtain ⟨g,e⟩ := section_exists h
  intro m w sep
  have a := (separate g).mpr sep
  obtain ⟨C,t⟩ := b m _ ((separate (replace ref)).mpr a)
  have l := difference h hc ((marked_iff h).mp s) m _ a
  rw [cancel _ g e] at l
  refine ⟨1+C,?_⟩
  filter_upwards [t,Metric.tendsto_nhds.mp l 1 one_pos] with n q r
  rw [dist_zero_right] at r
  exact le_trans (norm_le_norm_sub_add _ _) (add_le_add r.le q)

theorem joint_iff (h : IsBare X mix ι) (hc : IsCutoff c) (hp : ∀ m, 0 < p m) :
    X.Bounded c β ∧ NullReference X ι c β ref ↔
    bareBound p N c β mix ∧ marked p N c β Z mix ref := by
  constructor
  · rintro ⟨b,a⟩
    refine ⟨?_,(marked_iff h).mpr (slots_of_null hc hp b a)⟩
    intro m w sep
    simpa only [polynomials h] using b m _ ((separate ι).mpr sep)
  · rintro ⟨b,s⟩
    exact ⟨bounded_of_marked h hc b s,null_of_slots ((marked_iff h).mp s)⟩

end
end TargetBareTransport

#print axioms TargetBareTransport.bareBound
#print axioms TargetBareTransport.difference
#print axioms TargetBareTransport.bounded_of_marked
#print axioms TargetBareTransport.joint_iff
