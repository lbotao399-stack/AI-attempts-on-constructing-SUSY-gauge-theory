import SectorGap.AxisStar
import SectorGap.AxisForm
import SectorGap.AxisSpace

/-!
# Filling the six by six matrix

The four rates are for the scalar pair, the temporal and first spatial
diagonal, and a single scalar–time entry. Each row below is reconstructed
in the order φ, φ̄, R₀, R₁, R₂, R₃.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open LatticeDag.Xi LatticeDag.Charges

variable {T : Theory} {K : Ker T.L}

def Drop {L : Type} [AddCommGroup L] [Module ℂ L] (K : Ker L) (X Y : L) : Prop :=
  ∀ d, 0 < d → Silent K d X Y

theorem Drop.left {X Y : T.L} (h : Drop K X Y) {a b : Fin 6} : Rate K a b X Y 0 :=
  vanishing fun d hd => (h d hd).1

theorem Drop.right {X Y : T.L} (h : Drop K X Y) {a b : Fin 6} : Rate K a b Y X 0 :=
  vanishing fun d hd => (h d hd).2

theorem across (cl : Clauses T K) (c : ChiralLabelsT T) {X : T.L}
    (x : T.rot (halfA,halfB) X = X) (y : T.rot (cycleA,cycleB) X = X) :
    Drop K X (T.R 1) ∧ Drop K X (T.R 2) ∧ Drop K X (T.R 3) :=
  ⟨fun _ hd => (space_zero cl hd c x y).1,
   fun _ hd => (space_zero cl hd c x y).2.1,
   fun _ hd => (space_zero cl hd c x y).2.2⟩

structure Seen (T : Theory) (K : Ker T.L) (u : Leading) : Prop where
  scalar : Rate K 0 1 T.φ T.φb u.scalar
  time : Rate K 2 2 (T.R 0) (T.R 0) u.time
  space : Rate K 3 3 (T.R 1) (T.R 1) u.space
  cross : Rate K 0 2 T.φ (T.R 0) 0

set_option maxHeartbeats 800000 in
theorem Seen.fill {u : Leading} (r : Seen T K u) (cl : Clauses T K) (c : ChiralLabelsT T)
    (m : Mirror T K) {ξ : ℂ} (p : ∀ d, 0 < d → entry K d T.φ T.φ = ξ) :
    ∀ a b, Rate K a b (channels T.φ T.φb T.R a) (channels T.φ T.φb T.R b)
      (u.matrix a b) := by
  obtain ⟨p1,p2,p3⟩ := across cl c (c.φ_scalar _).1 (c.φ_scalar _).1
  obtain ⟨b1,b2,b3⟩ := across cl c (c.φ_scalar _).2 (c.φ_scalar _).2
  obtain ⟨t1,t2,t3⟩ := across cl c (X := T.R 0) (half_vec c 0) (cycle_vec c 0)
  have d12 : Drop K (T.R 1) (T.R 2) := fun _ hd => (separate cl hd c).1
  have d31 : Drop K (T.R 3) (T.R 1) := fun _ hd => (separate cl hd c).2.1
  have d32 : Drop K (T.R 3) (T.R 2) := fun _ hd => (separate cl hd c).2.2
  have b := m.cross r.cross
  intro i j
  rw [u.value]
  fin_cases i <;> fin_cases j <;>
    (first | rw [if_pos (by decide)] | rw [if_neg (by decide)])
  · exact vanishing p
  · exact r.scalar
  · exact r.cross
  · exact p1.left
  · exact p2.left
  · exact p3.left
  · exact r.scalar.transport (fun _ => rfl) (fun _ hd => scalar_pair cl c hd)
  · exact vanishing (fun _ hd => m.constant p _ hd 1 one_pos)
  · exact b.flip fun _ hd => by
      rw [time_pair cl c (fun g => (c.φ_scalar g).2) hd,neg_neg]
  · exact b1.left
  · exact b2.left
  · exact b3.left
  · exact r.cross.flip (fun _ hd => time_pair cl c (fun g => (c.φ_scalar g).1) hd)
  · exact b
  · exact r.time
  · exact t1.left
  · exact t2.left
  · exact t3.left
  · exact p1.right
  · exact b1.right
  · exact t1.right
  · exact r.space
  · exact d12.left
  · exact d31.right
  · exact p2.right
  · exact b2.right
  · exact t2.right
  · exact d12.right
  · exact r.space.transport (fun _ => rfl) (fun _ hd => (isotropic cl hd c).1.symm)
  · exact d32.right
  · exact p3.right
  · exact b3.right
  · exact t3.right
  · exact d31.left
  · exact d32.left
  · exact r.space.transport (fun _ => rfl) (fun _ hd => (isotropic cl hd c).2.symm)

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.Drop.left
#print axioms SectorGap.AxisTest.Drop.right
#print axioms SectorGap.AxisTest.across
#print axioms SectorGap.AxisTest.Seen.fill
