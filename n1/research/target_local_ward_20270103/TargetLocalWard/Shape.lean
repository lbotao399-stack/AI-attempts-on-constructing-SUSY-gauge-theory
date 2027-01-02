import TargetLocalWard.Lift
import TargetLocalWard.Reduce

/-! Link-type constants on a lifted patch are restrictions of one exact site gradient per colour. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
def directional (c : Fin 3 → Fin 4 → ℝ) : Frame N := fun a e => c a e.2

theorem on_lift {P : Set (Edge N)} (hl : Lifted P) {x : Frame N}
    (c : Fin 3 → Fin 4 → ℝ) (hc : ∀ a, ∀ e ∈ P, x a e = c a e.2) :
    OnGradient P x := by
  rcases hl with ⟨ℓ,hℓ⟩
  intro a
  refine ⟨fun v => -(∑ i, c a i * ℓ v i),fun e he => ?_⟩
  simp only [hc a e he,gradient,hℓ e he,mul_add,Finset.sum_add_distrib]
  simp [mul_ite]

theorem directional_on {P : Set (Edge N)} (hl : Lifted P) (c : Fin 3 → Fin 4 → ℝ) :
    OnGradient P (directional c) :=
  on_lift hl c fun _ _ _ => rfl

theorem lift_small (P : Finset (Edge N)) (h : P.card < N.val) :
    Lifted (P : Set (Edge N)) := by
  classical
  let ends := P.image fun e => (e.1 + unitStep e.2 : Lattice N) e.2
  have he : ends.card < Fintype.card (ZMod N.val) := by
    rw [ZMod.card]
    exact lt_of_le_of_lt Finset.card_image_le h
  have hz : ∃ b : ZMod N.val, b ∉ ends := by
    by_contra! hh
    have hu : ends = Finset.univ := Finset.eq_univ_of_forall hh
    simp only [hu,Finset.card_univ,lt_self_iff_false] at he
  obtain ⟨b,hb⟩ := hz
  apply lifted_of_misses (b:=fun _ => b)
  intro e he hbe
  exact hb (Finset.mem_image.mpr ⟨e,he,hbe⟩)

end
end TargetLocalWard

#print axioms TargetLocalWard.directional
#print axioms TargetLocalWard.on_lift
#print axioms TargetLocalWard.directional_on
#print axioms TargetLocalWard.lift_small
