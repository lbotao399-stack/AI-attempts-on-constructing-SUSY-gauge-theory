import TargetBareSeeds.Column
import TargetBareSeeds.Seed

/-! One signed word of any finite order. Each induction step uses boundedness obtained in the preceding step. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareTransport
open TargetBareDifferences (D code family family_path family_reference Seeds)
open TargetBareClover (mixtures reference)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
  {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {F : Seeds}
variable (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ)
open TargetBareDifferences (Axis Path)
variable {m : ℕ} {u w : Word Y.R} {f : Test}
theorem coded_column (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : Tendsto (fun n => (N m n : ℝ)) atTop atTop) (β : ℕ → ℕ → ℝ) (s : Path) (v : Bare) :
    Column Y c β m (embedSeed h k) (κ (code s v)) [(ι v,s)] := by
  induction s with
  | nil =>
    rw [← embed_bare h k]
    exact simple c β m _ _
  | cons a s ih =>
    intro u w b f hsep
    have hi := TargetBareTransport.insert hsep (κ (code s v))
    apply (lower_signed k hc hp hN (ih.bound b) hi a).trans
    exact ih u w b (step a f) (shrink hi (step_sub _ _))

theorem target_column (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (m : ℕ) (u : Field → ℂ) :
    Column Y c β m (embedSeed h k) (Y.b u) [(X.b u,[])] := by
  rw [← embed_target h k]
  exact simple c β m _ _

theorem reference_column (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (m : ℕ) (u : Field → ℂ) :
    Column Y c β m (embedSeed h k) (κ (reference u)) [(ι (reference u),[])] := by
  have H := simple c β m (embedSeed h k) (ι (reference u))
  rw [embed_bare] at H
  apply H.congr
  intro n w w' f
  apply same_field k
  rw [family_reference,family_path]
  rfl

theorem defect_column (hc : IsCutoff c) (β : ℕ → ℕ → ℝ)
    (m : ℕ) (u : Field → ℂ) :
    Column Y c β m (embedSeed h k) (Y.b u - κ (reference u))
      [(X.b u - ι (reference u),[])] := by
  have H := simple c β m (embedSeed h k) (X.b u - ι (reference u))
  rw [map_sub,embed_target,embed_bare] at H
  intro a b B f hs
  apply close.trans _ (H a b B f (TargetBareTransport.insert hs _))
  apply close.eq
  intro n
  have hsep := TargetBareTransport.insert hs (Y.b u)
  have e : family p N F m n (reference u) = family p N F m n (code [] (reference u)) := by
    rw [family_reference,family_path]
    rfl
  rw [slot_sub hc β n _ hsep,slot_sub hc β n _ hsep,same_field k c β m n e]

end
end TargetBareSeeds

#print axioms TargetBareSeeds.coded_column
#print axioms TargetBareSeeds.target_column
#print axioms TargetBareSeeds.reference_column
#print axioms TargetBareSeeds.defect_column
