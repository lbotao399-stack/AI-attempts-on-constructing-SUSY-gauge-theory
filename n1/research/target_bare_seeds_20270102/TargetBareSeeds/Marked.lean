import TargetBareSeeds.Prices

/-! The original reference insertion is kept at its literal position. Only the two spectator lists are expanded. -/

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
theorem holds_mark {a : Field → ℂ} (u w : Word Y.R)
    {v : Word X.R} {f : Test}
    (hv : v ∈ expand (dataOf (terms h k) u ++ singleDefect X Y ι κ a f ++ dataOf (terms h k) w)) :
    ∃ l r : Word X.R, v = l ++ (defect X ι a,f) :: r := by
  simp only [expand_append,expand_defect,joinWords,List.mem_flatMap,List.mem_map] at hv
  obtain ⟨t,⟨l,_,s,hs,rfl⟩,r,_,rfl⟩ := hv
  obtain rfl := List.mem_singleton.mp hs
  exact ⟨l,r,by simp⟩

include h k in
theorem marked_forward (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (hb : X.Bounded c β)
    (H : slotTest X ι c β reference) : slotTest Y κ c β reference := by
  intro m a u w f sep
  let q := dataOf (terms h k) u ++ singleDefect X Y ι κ a f ++ dataOf (terms h k) w
  have good : Approved h k q :=
    Approved.append h k (Approved.append h k (forward h k _) (hold_defect h k _ _)) (forward h k _)
  have e : body q = u ++ (defect Y κ a,f) :: w := by
    simp only [q,body_append,body_data,body_defect,List.append_assoc,List.singleton_append]
  have hpq : Separate (p m) (body q) := e.symm ▸ (show Separate (p m) (u ++ (defect Y κ a,f) :: w) from sep)
  have t := (move_word h k hc hp (hN m) hb good hpq).2
  rw [e] at t
  apply t.limit
  apply vanish (expand q) (X.value c β m)
  intro v hv
  have ss := (expansion_inside q hv).sep hpq
  obtain ⟨l,r,rfl⟩ := holds_mark h k u w hv
  exact H m a l r f ss

include h k in
theorem marked_back (hc : IsCutoff c)
    (H : slotTest Y κ c β reference) : slotTest X ι c β reference := by
  intro m a u w f sep
  let l := words (embedSeed h k) u
  let r := words (embedSeed h k) w
  have e : words (embedSeed h k) (u ++ (X.b a - ι (reference a),f) :: w) =
      l ++ (Y.b a - κ (code [] (reference a)),f) :: r := by
    simp only [l,r,words,List.map_append,List.map_cons,map_sub,embed_bare,embed_target]
  have sl := (separate (embedSeed h k)).mpr sep
  rw [e] at sl
  have hs := TargetBareTransport.insert sl (Y.b a)
  have t := H m a l r f (TargetBareTransport.insert sl _)
  apply t.congr
  intro n
  rw [← embed_word h k c β m n,e,slot_sub hc β n _ hs,slot_sub hc β n _ hs]
  have eq : family p N F m n (reference a) = family p N F m n (code [] (reference a)) := by
    rw [family_reference,family_path]
    rfl
  rw [same_field k c β m n eq]

include h k in
theorem joint (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (β : ℕ → ℕ → ℝ) :
    (Y.Bounded c β ∧ NullReference Y κ c β reference) ↔
      (X.Bounded c β ∧ NullReference X ι c β reference) := by
  constructor
  · rintro ⟨b,t⟩
    exact ⟨bounded_back b h k,null_of_slots (marked_back h k hc (slots_of_null hc hp b t))⟩
  · rintro ⟨b,t⟩
    exact ⟨(bounded_iff h k hc hp hN β).mpr b,
      null_of_slots (marked_forward h k hc hp hN b (slots_of_null hc hp b t))⟩

end
end TargetBareSeeds

#print axioms TargetBareSeeds.holds_mark
#print axioms TargetBareSeeds.marked_forward
#print axioms TargetBareSeeds.marked_back
#print axioms TargetBareSeeds.joint
