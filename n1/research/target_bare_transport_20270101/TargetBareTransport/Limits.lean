import TargetBareTransport.Value

/-! Transport is by precomposition at each cutoff and period. The indices and all separation conditions are unchanged. -/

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

theorem bounded (h : IsBare X mix ι) (k : IsBare Y mix κ)
    (b : X.Bounded c β) : Y.Bounded c β := by
  intro m w hw
  obtain ⟨C,s⟩ := b m _ ((separate (relabel k h)).mpr hw)
  exact ⟨C, by simpa only [value] using s⟩

def before (h : IsBare X mix ι) (k : IsBare Y mix κ) (S : ℕ → Word Y.R → ℂ) :
    ℕ → Word X.R → ℂ := fun m w => S m (words (relabel h k) w)

theorem cutoff (h : IsBare X mix ι) (k : IsBare Y mix κ)
    (s : Y.CutoffLimit c β φ S) : X.CutoffLimit c β φ (before h k S) := by
  intro m w hw
  simpa only [value,before] using s m _ ((separate (relabel h k)).mpr hw)

theorem period (h : IsBare X mix ι) (k : IsBare Y mix κ) (e : PeriodLimit ψ S W) :
    PeriodLimit ψ (before h k S) (W ∘ words (relabel h k)) := by
  intro w hw
  exact e _ ((disjoined (relabel h k)).mpr hw)

theorem null_at (h : IsBare X mix ι) (k : IsBare Y mix κ) (d : ℝ)
    (T : Word Y.R → ℂ) (x : X.R) (e : NullAt d (T ∘ words (relabel h k)) x) :
    NullAt d T (relabel h k x) := by
  intro u v f sep
  have s := (separate (relabel k h)).mpr sep
  rw [append] at s
  simp only [words,List.map_cons,inverse] at s
  have a := e (words (relabel k h) u) (words (relabel k h) v) f s
  rw [Function.comp_apply,append,undo] at a
  simpa [words, List.map_map, Function.comp_def, inverse] using a

theorem reference (h : IsBare X mix ι) (k : IsBare Y mix κ)
    (d : NullReference X ι c β ref) : NullReference Y κ c β ref := by
  intro φ S mono s m u
  have a := null_at h k (p m) (S m) _ (d φ _ mono (cutoff h k s) m u)
  rwa [map_sub,on_target,on_bare] at a

end
end TargetBareTransport

#print axioms TargetBareTransport.bounded
#print axioms TargetBareTransport.before
#print axioms TargetBareTransport.cutoff
#print axioms TargetBareTransport.period
#print axioms TargetBareTransport.null_at
#print axioms TargetBareTransport.reference
