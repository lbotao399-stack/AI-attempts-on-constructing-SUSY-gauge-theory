import StripBound.States

/-! Finite sums preserve a common growth rate with state-dependent constants. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
variable {F K : Packet}
def Dominated (B : ℕ → ℝ) (x : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖x k‖ ≤ C * B k

variable {B : ℕ → ℝ} {X Y : ℕ → ℂ}

theorem Dominated.congr (h : Dominated B X) (e : ∀ k, X k = Y k) :
    Dominated B Y := (funext e : X = Y) ▸ h

theorem Dominated.add (h : Dominated B X) (g : Dominated B Y) :
    Dominated B (fun k => X k + Y k) := by
  obtain ⟨C,c,p⟩ := h
  obtain ⟨D,d,q⟩ := g
  exact ⟨C+D,add_nonneg c d,fun k =>
    (norm_add_le _ _).trans ((add_le_add (p k) (q k)).trans_eq (add_mul C D (B k)).symm)⟩

theorem Dominated.scale (h : Dominated B X) (a : ℂ) :
    Dominated B (fun k => a * X k) := by
  obtain ⟨C,c,p⟩ := h
  refine ⟨‖a‖*C,mul_nonneg (norm_nonneg _) c,fun k => ?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (p k) (norm_nonneg _)

theorem Dominated.zero (B : ℕ → ℝ) : Dominated B (fun _ => 0) :=
  ⟨0,le_rfl,fun _ => by simp⟩

theorem Dominated.sum {α : Type*} [Fintype α] {g : α → ℕ → ℂ}
    (h : ∀ i, Dominated B (g i)) : Dominated B (fun k => ∑ i, g i k) := by
  choose C c p using h
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => c i),fun k => ?_⟩
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => p i k))

theorem Dominated.combo (c : Fin n → ℂ) (z : Fin n → Fin n → ℕ → ℂ)
    (h : ∀ i j, Dominated B (z i j)) :
    Dominated B (fun k => ∑ i, ∑ j, conj (c i) * c j * z i j k) :=
  Dominated.sum (fun i => Dominated.sum (fun j => (h i j).scale (conj (c i) * c j)))

def atom (h : Positive u) : Packet := ⟨1,fun _ => 1,fun _ => u,fun _ => h⟩

theorem atom_pair (S : Schwinger) (o : Ops) (h : Positive u) (g : Positive v) :
    bracket S o (atom h) (atom g) = pairing S o u v := by
  simp [atom,bracket]

theorem single_cs (q : Laws S G o) (hu : Positive u) (hv : Positive v) :
    ‖pairing S o u v‖^2 ≤ ‖pairing S o u u‖ * ‖pairing S o v v‖ := by
  have e := schwarz q (atom hu) (atom hv)
  rwa [square_eq q,square_eq q,atom_pair,atom_pair,atom_pair] at e

#print axioms StripBound.Dominated
#print axioms StripBound.Dominated.congr
#print axioms StripBound.Dominated.add
#print axioms StripBound.Dominated.scale
#print axioms StripBound.Dominated.zero
#print axioms StripBound.Dominated.sum
#print axioms StripBound.Dominated.combo
#print axioms StripBound.atom
#print axioms StripBound.atom_pair
#print axioms StripBound.single_cs

end StripBound
end
