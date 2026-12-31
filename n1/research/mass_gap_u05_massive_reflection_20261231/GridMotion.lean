import MassBridge.Permutation

/-! Reflection axes and shift axes differ by one. Translate supported ordered words by each coarse grid vector. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}

def MassTranslation (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, ∀ (𝓥 : Finset Label) (δ : ℝ) (q : Fin 4 → ℤ), (∀ V ∈ 𝓥, V ∈ D.G) → 0 < δ →
    ∀ᶠ N in atTop, ∀ w : Word, (∀ p ∈ w, p.1 ∈ 𝓥) → Inside tr i δ w →
      Inside tr i δ (w.map (shiftM ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => D.a₀ * q μ))) →
      massWord D i N (w.map (shiftM ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => D.a₀ * q μ))) =
        massWord D i N w
theorem in_box (hd : 0 < δ) (e : Inside tr i δ w) (p : Mark) (hp : p ∈ w) :
    InBox tr i p.2 :=
  fun x hx μ => (e p hp x hx μ).trans_lt (sub_lt_self _ hd)

theorem grid_move (hG : Grid D) (p : NumberData D z) : MassTranslation D := by
  refine Eventually.of_forall fun i _ δ q _ hδ => ?_
  filter_upwards [hG.sites] with N e w _ a b
  obtain ⟨k,hk⟩ := e
  let d : Fin 4 → ℤ := fun ν => k * q (ν+1)
  have h : (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun μ => D.a₀ * q μ) = latticeVec tr N d := by
    ext μ
    rw [vec_apply]
    change D.a₀ * q μ = _
    rw [hk]
    simp only [d,sub_add_cancel,Int.cast_mul,Int.cast_natCast]
    ring
  rw [h] at b ⊢
  apply translate_word p i N d w (in_box hδ a)
  intro x hx
  exact in_box hδ b (shiftM _ x) (List.mem_map_of_mem hx)

theorem mass_empty (D : Notes tr) (i N : ℕ) : ‖massWord D i N []‖ ≤ 1 := by
  have e : massWord D i N [] = wordVal (restore D) D.z i N [] := rfl
  rw [e]
  exact wordVal_nil _ _ _ _

#print axioms MassBridge.MassTranslation
#print axioms MassBridge.in_box
#print axioms MassBridge.grid_move
#print axioms MassBridge.mass_empty

end MassBridge
end
