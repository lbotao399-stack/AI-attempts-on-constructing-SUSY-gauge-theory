import TargetBareSeeds.Ordered

/-! The two directions of the fixed-period bound and recovery of the original cutoff values. -/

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
theorem bounded_back (hy : Y.Bounded c β) (h : IsBare X (mixtures F) ι)
    (k : IsBare Y (family p N F) κ) : X.Bounded c β := by
  intro m v sep
  simpa only [embed_word] using hy m _ ((separate (embedSeed h k)).mpr sep)

include h k in
theorem bounded_iff (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (β : ℕ → ℕ → ℝ) :
    Y.Bounded c β ↔ X.Bounded c β := by
  refine ⟨fun hy => bounded_back hy h k,?_⟩
  intro hb m v sep
  have hpv := move_word h k hc hp (hN m) hb (forward h k v) (by rwa [body_data])
  rw [body_data] at hpv
  exact hpv.1

theorem sum_limit {A : Type} (l : List A) (f : ℕ → A → ℂ) (z : A → ℂ)
    (H : ∀ a ∈ l, Tendsto (fun n => f n a) atTop (𝓝 (z a))) :
    Tendsto (fun n => (l.map (f n)).sum) atTop (𝓝 (l.map z).sum) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (H a List.mem_cons_self).add (ih (fun e he => H e (List.mem_cons_of_mem _ he)))

theorem vanish {A : Type} (l : List A) (f : ℕ → A → ℂ)
    (H : ∀ a ∈ l, Tendsto (fun n => f n a) atTop (𝓝 0)) :
    Tendsto (fun n => (l.map (f n)).sum) atTop (𝓝 0) := by
  simpa using sum_limit l f (fun _ => 0) H

def pull (E : X.R → Y.R) (S : ℕ → Word Y.R → ℂ) (m : ℕ) (w : Word X.R) :=
  S m (words E w)

theorem seed_limit {φ : ℕ → ℕ} {S : ℕ → Word Y.R → ℂ}
    (hl : Y.CutoffLimit c β φ S) : X.CutoffLimit c β φ (pull (embedSeed h k) S) := by
  intro m w sep
  simpa only [embed_word,pull] using hl m _ ((separate (embedSeed h k)).mpr sep)

theorem original_values (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : Tendsto (fun n => (N m n : ℝ)) atTop atTop) (hb : X.Bounded c β)
    {φ : ℕ → ℕ} {S : ℕ → Word Y.R → ℂ} (mono : StrictMono φ)
    (hl : Y.CutoffLimit c β φ S) (H : Approved h k q) (sep : Separate (p m) (body q)) :
    S m (body q) = ((expand q).map (pull (embedSeed h k) S m)).sum := by
  have hf := (move_word h k hc hp hN hb H sep).2
  have hs := sum_limit (expand q) (fun n => X.value c β m (φ n)) (pull (embedSeed h k) S m)
    (fun _ he => seed_limit h k hl m _ ((expansion_inside q he).sep sep))
  exact tendsto_nhds_unique (hl m _ sep)
    (close.limit ((show Tendsto _ _ _ from hf).comp mono.tendsto_atTop) hs)

end
end TargetBareSeeds

#print axioms TargetBareSeeds.bounded_back
#print axioms TargetBareSeeds.bounded_iff
#print axioms TargetBareSeeds.sum_limit
#print axioms TargetBareSeeds.vanish
#print axioms TargetBareSeeds.pull
#print axioms TargetBareSeeds.seed_limit
#print axioms TargetBareSeeds.original_values
