import TargetBareTransport.OneSlot
import TargetBareTransport.SlotLinear

/-! Finite telescoping before taking limits. No division by a one-point reading and no cost uniform in the length is needed here. -/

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

theorem telescope (hc : IsCutoff c)
    (s : slotTest X ι c β ref) (m : ℕ) (u : Word X.R) (v : Word Input)
    (sep : Separate (p m) (u ++ words (evaluate X ι) v)) :
    Tendsto (fun n => X.value c β m n (u ++ words (evaluate X ι) v) -
      X.value c β m n (u ++ words (ι ∘ replace ref) v)) atTop (𝓝 0) := by
  induction v generalizing u with
  | nil => simp [words]
  | cons e v ih =>
    let a := evaluate X ι e.1
    let b := ι (replace ref e.1)
    let w := words (evaluate X ι) v
    have eq : a - b = X.b e.1.1 - ι (ref e.1.1) := by
      simp only [a,b,evaluate,replace,LinearMap.coprod_apply,LinearMap.id_apply,
        map_add,add_sub_add_right_eq_sub]
    have first : Separate (p m) (u ++ (a,e.2) :: w) := sep
    have z := s m e.1.1 u w e.2 (insert first _)
    rw [← eq] at z
    have r := ih (u ++ [(b,e.2)]) (by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using insert first b)
    have step := fun n => slot_sub hc β n b first
    have both := z.add r
    simp only [step,w,List.append_assoc,List.cons_append,List.nil_append,
      sub_add_sub_cancel,zero_add] at both
    exact both

end
end TargetBareTransport

#print axioms TargetBareTransport.telescope
