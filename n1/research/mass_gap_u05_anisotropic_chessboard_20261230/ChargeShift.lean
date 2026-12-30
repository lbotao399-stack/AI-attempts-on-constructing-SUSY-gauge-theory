import StripBound.Dual
import MassLift.Prices

/-! Ordered scalar subtraction at a fixed period along any cofinal ultrafilter. -/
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
open MassLift
variable {R : Renormalization tr} {z₀ : Scalar}
def acting (g : Word → ℂ) (u : Word) : Word → ℂ
  | [] => g u
  | p :: t => acting g (u ++ [p]) t - g [p] * acting g u t

theorem acting_rule (g : Word → ℂ) : Translation (acting g) (fun p => g [p]) := by
  intro u p t
  rw [acting]

def toll (L : Word → ℝ) (w : Word) := (w.map fun p => 1 + L [p]).prod

theorem toll_join (L : Word → ℝ) (u v : Word) : toll L (u ++ v) = toll L u * toll L v := by
  simp [toll]

theorem toll_pos (p : ∀ w, 0 ≤ L w) (w : Word) : 0 < toll L w := by
  induction w with
  | nil => simp [toll]
  | cons q w ih =>
    exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (p [q])) ih

theorem acting_bound {g : Word → ℂ} (C : ℝ)
    (a : ∀ u, u.Sublist w → ‖g u‖ ≤ C) :
    ‖acting g [] w‖ ≤ C * toll (fun v => ‖g v‖) w := by
  apply (acting_rule g).weighted w [] (fun _ => 1) C
  intro s hs
  simpa [acting,List.map_const',List.prod_replicate] using a s hs

theorem acting_limit (u v : Word)
    (a : ∀ l, l.Sublist v → Tendsto (fun N => wordVal D.R D.z i N (u ++ l)) 𝒰
      (𝓝 (value D i 𝒰 (u ++ l))))
    (b : ∀ p ∈ v, Tendsto (fun N => wordVal D.R D.z i N [p]) 𝒰 (𝓝 (value D i 𝒰 [p]))) :
    Tendsto (fun N => mixed D.R D.z i N (marginalAt D.R D.z i N) u v) 𝒰
      (𝓝 (acting (value D i 𝒰) u v)) := by
  induction v generalizing u with
  | nil =>
    simpa only [acting,List.append_nil,start] using a [] (List.Sublist.refl _)
  | cons p v ih =>
    have bp := fun q (hq : q ∈ v) => b q (List.mem_cons_of_mem _ hq)
    have keep := ih (u ++ [p]) (fun l hl => by simpa using a _ (hl.cons₂ p)) bp
    have drop := ih u (fun l hl => a l (hl.cons p)) bp
    rw [acting]
    refine (keep.sub ((b _ List.mem_cons_self).mul drop)).congr' ?_
    exact Eventually.of_forall fun N => (translate D.R D.z i N _ u p v).symm

def RawCharge (D : Notes tr) (i : ℕ) (𝒰 : Ultrafilter ℕ) (w : Word) (Y : ℝ) : Prop :=
  ∃ C, (∀ u, u.Sublist w →
    Tendsto (fun N => wordVal D.R D.z i N u) 𝒰 (𝓝 (value D i 𝒰 u)) ∧ sizeAt D i 𝒰 u ≤ C) ∧
    C * toll (sizeAt D i 𝒰) w ≤ Y

theorem RawCharge.center (h : RawCharge D i 𝒰 w X) :
    ∃ z, Tendsto (fun N => wordVal D.R (MassLift.mean D.R) i N w) 𝒰 (𝓝 z) ∧ ‖z‖ ≤ X := by
  obtain ⟨C,a,b⟩ := h
  refine ⟨acting (value D i 𝒰) [] w,?_,(acting_bound C (fun v hv => (a v hv).2)).trans b⟩
  simp only [← recentered D.R D.z]
  exact acting_limit [] w (fun l hl => (a _ hl).1) (fun p hp => (a _ (List.singleton_sublist.2 hp)).1)

#print axioms StripBound.acting
#print axioms StripBound.acting_rule
#print axioms StripBound.toll
#print axioms StripBound.toll_join
#print axioms StripBound.toll_pos
#print axioms StripBound.acting_bound
#print axioms StripBound.acting_limit
#print axioms StripBound.RawCharge
#print axioms StripBound.RawCharge.center

end StripBound
end
