import PairedWords.JetTable

/-! At the recentered link plane, reflection permutes the actual sites and gives one minus sign per normal derivative. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {R : ℝ} {V : Label} {f : Test} {v : E4}
open LatticeMove
variable {s : Direction} {N m : ℕ} {z : ScalarMap}
open TwistedVacuum
variable {n : ℕ}

def planePerm (a : Fin 4) : Site n ≃ Site n where
  toFun := reflect a
  invFun := reflect a
  left_inv := reflect_twice a
  right_inv := reflect_twice a

structure JetTable.Mirror (K : JetTable n) (μ : Fin 4) (V W : Label) : Prop where
  orders : K.orders W = K.orders V
  entry : ∀ x, ∀ γ ∈ K.orders V,
    K.entry W (reflect (μ-1) x) γ =
      LatticeDag.Symmetry.sign (μ-1) γ * conj (K.entry V x γ)

theorem JetTable.Mirror.average {K : JetTable n} {W : Label} (h : K.Mirror μ V W) :
    K.average.Mirror μ V W := by
  refine ⟨h.orders,?_⟩
  intro x γ hγ
  simp only [JetTable.average]
  rw [← mean_equiv (planePerm (μ-1)),← mean_star,← mean_mul]
  exact mean_congr (fun j => h.entry j γ hγ)

theorem derivative_mirror (tr : Trajectory) (i N : ℕ) (μ : Fin 4) (f : Test)
    (γ : List (Fin 4)) (x : Site (tr.size i N)) :
    profile γ (shiftT (delta tr μ N) (reflT μ f)) (tr.pos i N (reflect (μ-1) x)) =
      LatticeDag.Symmetry.sign (μ-1) γ *
        conj (profile γ (shiftT (delta tr μ N) f) (tr.pos i N x)) := by
  have e : ∀ y, reflT μ f y = star (f (flipL (μ - 1 + 1) y)) := by
    rw [sub_add_cancel]
    intro y
    rfl
  rw [profile_shift (v := delta tr μ N) (f := reflT μ f) (fun _ => rfl),
    profile_shift (v := delta tr μ N) (f := f) (g := shiftT (delta tr μ N) f) (fun _ => rfl),profile_flip e,
    sub_add_cancel]
  change _ * star (profile γ f (LatticeDag.BoundsSplit.flip μ
    (position tr i N μ (reflect (μ-1) x)))) = _
  rw [position_reflect,flip_flip]
  rfl

#print axioms PairedWords.planePerm
#print axioms PairedWords.JetTable.Mirror
#print axioms PairedWords.JetTable.Mirror.average
#print axioms PairedWords.derivative_mirror

end PairedWords
end
