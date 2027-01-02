/-! Tests the Lean 4 default-law parameter pattern in the proposed Pull_P and
Parcel patches. The boot claim is concrete equality to a beta-indexed map,
not an arbitrary Prop. This is not a native or physical proof. -/
structure PullProbe (L : Nat → Nat) (bootLaw : Nat → Nat := fun _ => 0) : Prop where
  body : ∀ n, L n = L 0
  boot : L 0 = bootLaw (L 1)

example : PullProbe (fun _ => 0) := ⟨fun _ => rfl, rfl⟩
example (p : PullProbe (fun _ => 0)) : (fun _ : Nat => 0) 0 = 0 := p.boot
example : PullProbe (fun _ => 1) (bootLaw := fun β => β) := ⟨fun _ => rfl, rfl⟩
example (p : PullProbe (fun _ => 1) (bootLaw := fun β => β)) : (1 : Nat) = 1 := p.boot

structure ParcelProbe (topLaw : Nat → Nat → Nat := fun _ _ => 0) where
  pilot : Nat
  gram : Nat → Nat
  pull : PullProbe gram (bootLaw := topLaw pilot)
example : ParcelProbe := ⟨0, fun _ => 0, ⟨fun _ => rfl, rfl⟩⟩
example : ParcelProbe (topLaw := fun _ β => β) := ⟨1, fun _ => 1, ⟨fun _ => rfl, rfl⟩⟩
