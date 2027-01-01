import TargetBareSeeds.Approved
import TargetBareSeeds.Inside

/-! Simultaneous transfer for a finite word, without a joint continuity assumption or a uniform budget for the word family. -/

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
variable {q q' : Packet X.R Y.R}
theorem move_all (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : Tendsto (fun n => (N m n : ℝ)) atTop atTop) (hb : X.Bounded c β)
    (H : Approved h k q) (u : Word X.R)
    (sep : Separate (p m) (words (embedSeed h k) u ++ body q)) :
    bounded (fun n => Y.value c β m n (words (embedSeed h k) u ++ body q)) ∧
    close (fun n => Y.value c β m n (words (embedSeed h k) u ++ body q))
      (fun n => ((expand q).map fun t => X.value c β m n (u ++ t)).sum) := by
  induction q generalizing u with
  | nil =>
    have su : Separate (p m) u := (separate (embedSeed h k)).mp (by simpa [body] using sep)
    simp only [body,List.map_nil,List.append_nil,expand,List.map_cons,List.sum_cons,List.sum_nil,
      add_zero,embed_word]
    exact ⟨hb m u su,close.refl _⟩
  | cons e q ih =>
    obtain ⟨⟨x,f⟩,L⟩ := e
    have prior : Approved h k q := fun a ha => H a (List.mem_cons_of_mem _ ha)
    have low (r : X.R) (t : Test)
        (hs : Separate (p m) (words (embedSeed h k) u ++ (embedSeed h k r,t) :: body q)) :
        bounded (fun n => Y.value c β m n
          (words (embedSeed h k) u ++ (embedSeed h k r,t) :: body q)) ∧
        close (fun n => Y.value c β m n
          (words (embedSeed h k) u ++ (embedSeed h k r,t) :: body q))
          (fun n => ((expand q).map fun v => X.value c β m n (u ++ (r,t) :: v)).sum) := by
      have a := ih prior (u ++ [(r,t)]) (by rw [push_one]; exact hs)
      simpa only [push_one,List.append_assoc,List.singleton_append] using a
    have prev (r : X.R) : positionBound Y c β m (words (embedSeed h k) u) (body q)
        (embedSeed h k r) := fun t hs => (low r t hs).1
    have slot := H _ List.mem_cons_self c β m hc hp hN
    change Column Y c β m (embedSeed h k) x L at slot
    change Separate (p m) (words (embedSeed h k) u ++ (x,f) :: body q) at sep
    refine ⟨slot.bound prev f sep,(slot _ _ prev f sep).trans ?_⟩
    simp only [sumSlot,expand,prepend_sum]
    exact close.sum (actions L f)
      (fun e n => Y.value c β m n
        (words (embedSeed h k) u ++ (embedSeed h k e.1,e.2) :: body q))
      (fun e n => ((expand q).map fun v => X.value c β m n (u ++ e :: v)).sum)
      (fun e he => (low e.1 e.2 (shrink sep (seed_support he))).2)

theorem move_word (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : Tendsto (fun n => (N m n : ℝ)) atTop atTop) (hb : X.Bounded c β)
    (H : Approved h k q) (sep : Separate (p m) (body q)) :
    bounded (fun n => Y.value c β m n (body q)) ∧
      close (fun n => Y.value c β m n (body q))
        (fun n => ((expand q).map (X.value c β m n)).sum) := by
  have hk := move_all h k hc hp hN hb H [] sep
  simpa only [words,List.map_nil,List.nil_append] using hk

end
end TargetBareSeeds

#print axioms TargetBareSeeds.move_all
#print axioms TargetBareSeeds.move_word
