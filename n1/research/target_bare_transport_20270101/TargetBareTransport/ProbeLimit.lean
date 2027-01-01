import TargetBareTransport.Ordered

/-! Equivalence at all periods and along the original cutoff sequence. No matrix inverse enters the proof. -/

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

open TargetLabelMotion

theorem probe_identity (h : IsBare X mix ι) (hc : IsCutoff c) (β : ℕ → ℕ → ℝ)
    (ref : (Field → ℂ) →ₗ[ℂ] Bare) {m : ℕ} (n : ℕ) {u v : Word Input}
    {f : Test} {a : Field → ℂ}
    (sep : Separate (p m) (u ++ ((a,-ref (faces a)),f) :: v)) :
    let P := fun x => physical (p m) (β m n) c (N m n) (Z m n) (mix m n)
      (u ++ ((x,-ref (faces x)),f) :: v)
    P a = ∑ l : Index, reduce a l * P (unit l) := by
  obtain ⟨L,e⟩ := physical_row h hc β n sep
  dsimp only
  simp only [e,evaluate,LinearMap.coprod_apply,map_neg,← sub_eq_add_neg]
  rw [probe_sum h ref a,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem probes_iff (h : IsBare X mix ι) (hc : IsCutoff c) :
    probes p N c β Z mix ref ↔ marked p N c β Z mix (ref.comp faces) := by
  constructor
  · intro h26 m a u v f hs
    let P := fun x n => physical (p m) (β m n) c (N m n) (Z m n) (mix m n)
      (u ++ ((x,-ref (faces x)),f) :: v)
    have lim : Tendsto (fun n => ∑ l : Index, reduce a l * P (unit l) n)
        atTop (𝓝 (∑ l : Index, reduce a l * (0 : ℂ))) := by
      refine tendsto_finsetSum _ fun l _ => Tendsto.const_mul _ ?_
      exact h26 m l u v f (insert hs _)
    simp only [mul_zero,Finset.sum_const_zero] at lim
    exact lim.congr' (.of_forall fun n =>
      (probe_identity h hc β ref (a := a) n hs).symm)
  · exact fun m0 m l u v f => m0 m (unit l) u v f

theorem normalize (h : IsBare X mix ι)
    (s : marked p N c β Z mix ref) :
    marked p N c β Z mix (ref.comp faces) := by
  rw [marked_iff h] at s ⊢
  intro m a u v f e
  have w := s m (faces a) u v f (insert e _)
  rw [same_target h] at w
  exact w

end
end TargetBareTransport

#print axioms TargetBareTransport.probe_identity
#print axioms TargetBareTransport.probes_iff
#print axioms TargetBareTransport.normalize
