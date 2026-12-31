import ChargeLimit.IntrinsicProbe

/-! All bilinear spectators can be discarded. In particular,
silence of the countable library forces silence of the entire
reflected norm list, for arbitrary tables. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}

def SilentPairs (B : TestFamily) (D : Data) (z y : ℂ) :=
  ∀ p : Slot B, p.read D z y = 0

lemma mixed_strength (h : SilentPairs B D z y)
    (c : Component) (i : Address B) (ν ρ σ β : Fin 4) :
    let a := window B i
    LatticeWard.mixed D z y c.val (.strength ρ σ β)
      (across a.plane (partialTest a.test ν)) a.test = 0 := by
  let a := window B i
  have hp := h (c,i,ν,ρ,σ,β)
  change divergenceTest D (euclideanRows z y) c.val (LatticeWard.first (.strength ρ σ β))
    (packetTest (twoSlots (across a.plane (partialTest a.test ν)) a.test)) = 0 at hp
  rw [divergence_mixed _ _ _ _ _ (a.early.diff ν).across.1 a.early.1] at hp
  exact (mul_eq_zero.mp hp).resolve_left (time_ne _)

theorem SilentPairs.reflected (h : SilentPairs B D z y) : LatticeWard.Silent B D z y := by
  intro c i
  let a := window B i
  have he : score D z y c.val a.plane a.test = 0 := by
    refine Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun b _ => ?_
    cases b with
    | bilinear r => simp [mark,lorentzRows,Frames.coefficient]
    | strength ρ σ β =>
      apply mul_eq_zero_of_right
      refine Finset.sum_eq_zero fun l _ => ?_
      cases l with
      | bilinear r => rw [show conjugation (.strength ρ σ β) (.bilinear r) = 0 from rfl,zero_mul]
      | strength r s γ => rw [mixed_strength h c i ν r s γ,mul_zero]
  exact congrArg Complex.re he

theorem sector_iff (W : IsWightman R) (B : TestFamily) (z y : ℂ) :
    SilentPairs B (sector R) z y ↔ conserved R z y :=
  ⟨fun h => (reflected B W z y).mp h.reflected,
    fun h p => p.vanish ((two_point_iff W z y).mpr h)⟩

end ChargeLimit.Intrinsic
