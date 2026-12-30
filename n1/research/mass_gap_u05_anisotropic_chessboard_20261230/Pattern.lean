import StripBound.Tariff
import StripBound.Selection

/-! Composable bounds before fixing the physical period or a cutoff subsequence. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
variable {r : ℕ} {B C X : ℝ} {S : List (Fin 4)}
open LatticeDag.FieldNodes
variable {𝒰 : Ultrafilter ℕ}
variable {n : ℕ} {Y : ℝ}
variable {s κ : ℝ} {G K : ℕ} {p : Mark} {A' : Finset Label}
variable {P : Budget D A} {R : Renormalization tr} {z₀ : MassLift.Scalar}
def Pattern (D : Notes tr) (ℓ t : ℝ) (n : ℕ) (w : Word) (Y : ℝ) : Prop :=
  ∃ (A : Finset Label) (κ : ℝ), Family D A ∧ 0 < κ ∧
    ∀ᶠ i in atTop, ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
    ∀ (A' : Finset Label), A ⊆ A' → ∀ b₀ : Board D A' ℓ i 𝒰, b₀.gap ≤ κ →
    -(tr.side i/2) ≤ t → t+n*ℓ ≤ tr.side i/2 → Laid b₀ t n w Y

theorem Room.pattern (g : Room A D.a₀ s κ P.r B t ℓ w) (y : Admissible D s)
    (hh : 0 < D.a₀) (hκ : 0 < κ) (k : κ ≤ 1) (b : 1 ≤ B) :
    Pattern D ℓ t 1 w (stripPrice P ℓ s B κ w.length) := by
  refine ⟨A,κ,P.family,hκ,?_⟩
  filter_upwards [P.late,y.2] with i z hi 𝒰 hu A' sub b₀ e l d
  obtain ⟨_,a⟩ := hi
  rw [Nat.cast_one,one_mul] at d
  exact pay_strip g a hh hκ k b (z 𝒰 hu).2.1 sub e l d

theorem Pattern.mono (a : Pattern D ℓ t n w X) (h : X ≤ Y) :
    Pattern D ℓ t n w Y := by
  obtain ⟨A,κ,f,g,r⟩ := a
  refine ⟨A,κ,f,g,?_⟩
  filter_upwards [r] with i b 𝒰 hu A' sub b₀ e l d
  exact (b 𝒰 hu A' sub b₀ e l d).mono h

theorem Pattern.empty (P : Budget D A) (t ℓ : ℝ) (n : ℕ) :
    Pattern D ℓ t n [] 1 := by
  refine ⟨A,1,P.family,zero_lt_one,?_⟩
  exact Eventually.of_forall fun _ _ _ _ _ b₀ _ _ _ => Laid.empty b₀ t n

theorem Pattern.join (a : Pattern D ℓ t n u X) (b : Pattern D ℓ (t+n*ℓ) m v Y) :
    Pattern D ℓ t (n+m) (u ++ v) (X*Y) := by
  classical
  obtain ⟨A,x,f,hx,p⟩ := a
  obtain ⟨A',y,f',hy,q⟩ := b
  refine ⟨A ∪ A',min x y,f.union f',lt_min hx hy,?_⟩
  filter_upwards [p,q] with i a b 𝒰 hu T sub b₀ e l r
  have u := b₀.width.pos
  have v := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) u.le
  have w := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) u.le
  rw [Nat.cast_add,add_mul] at r
  exact (a 𝒰 hu _ (fun _ h => sub (Finset.mem_union_left _ h)) b₀
    (e.trans (min_le_left _ _)) l (by linarith)).join
    (b 𝒰 hu _ (fun _ h => sub (Finset.mem_union_right _ h)) b₀
      (e.trans (min_le_right _ _)) (by linarith) (by linarith))

#print axioms StripBound.Pattern
#print axioms StripBound.Room.pattern
#print axioms StripBound.Pattern.mono
#print axioms StripBound.Pattern.empty
#print axioms StripBound.Pattern.join

end StripBound
end
