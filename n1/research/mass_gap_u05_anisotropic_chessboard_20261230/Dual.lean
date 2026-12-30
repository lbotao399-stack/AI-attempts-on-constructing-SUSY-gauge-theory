import StripBound.Inputs
import MassLift.Comparison

/-! Two different scalar shifts can be compared uniformly on a fixed word length. -/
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
variable {F G : List α → List α → ℂ} {e g : α → ℂ}
theorem dual_shift (r : Translation F e) (s : Translation G g)
    {M η : ℝ} (hm : 0 ≤ M) (he : 0 ≤ η) (t u : List α)
    (a : ∀ l, l.Sublist t → ‖F (u ++ l) [] - G (u ++ l) []‖ ≤ η)
    (k : ∀ l, l.Sublist t → ‖G (u ++ l) []‖ ≤ M)
    (b : ∀ q ∈ t, ‖e q‖ ≤ M ∧ ‖g q‖ ≤ M ∧ ‖e q-g q‖ ≤ η) :
    ‖F u t - G u t‖ ≤ η * (1 + 2*M)^t.length := by
  induction t generalizing u with
  | nil => simpa using a [] (List.Sublist.refl _)
  | cons p t ih =>
    have bt := fun q (h : q ∈ t) => b q (List.mem_cons_of_mem p h)
    have top := ih (u ++ [p]) (fun l hl => by simpa using a _ (hl.cons₂ p))
      (fun l hl => by simpa using k _ (hl.cons₂ p)) bt
    have bot := ih u (fun l hl => a l (hl.cons p)) (fun l hl => k l (hl.cons p)) bt
    have z := s.estimate hm t u (fun l hl => k l (hl.cons p)) (fun q h => (bt q h).2.1)
    have z' : ‖G u t‖ ≤ M*(1+2*M)^t.length :=
      z.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) _) hm)
    obtain ⟨hp,_,dp⟩ := b p List.mem_cons_self
    rw [r,s]
    rw [show F (u ++ [p]) t - e p * F u t - (G (u ++ [p]) t - g p * G u t) =
      (F (u ++ [p]) t - G (u ++ [p]) t) -
        (e p*(F u t-G u t) + (e p-g p)*G u t) by ring]
    refine (norm_sub_le _ _).trans ((add_le_add top (norm_add_le _ _)).trans ?_)
    rw [norm_mul,norm_mul,List.length_cons,pow_succ]
    exact (add_le_add le_rfl (add_le_add
      (mul_le_mul hp bot (norm_nonneg _) hm)
      (mul_le_mul dp z' (norm_nonneg _) he))).trans (by apply le_of_eq; ring)

def marginalAt (R : Renormalization tr) (z : Scalar) (i N : ℕ) (p : Mark) :=
  wordVal R z i N [p]

theorem recentered (R : Renormalization tr) (z : Scalar) (i N : ℕ) (w : Word) :
    mixed R z i N (marginalAt R z i N) [] w = wordVal R (MassLift.mean R) i N w := by
  apply finish
  rintro h ⟨V,f⟩
  rw [marginalAt,wordVal_single R _ h,add_sub_cancel]
  rfl

theorem recenter_step {R : Renormalization tr} {z : Scalar} {i N : ℕ}
    {η M : ℝ} (hm : 0 ≤ M) (he : 0 ≤ η)
    (a : ∀ l, l.Sublist w → ‖wordVal R z i N l - wordVal D.R D.z i N l‖ ≤ η)
    (b : ∀ l, l.Sublist w → ‖wordVal R z i N l‖ ≤ M ∧ ‖wordVal D.R D.z i N l‖ ≤ M) :
    ‖wordVal R (MassLift.mean R) i N w - wordVal D.R (MassLift.mean D.R) i N w‖ ≤
      η * (1 + 2*M)^w.length := by
  rw [← recentered R z, ← recentered D.R D.z]
  apply dual_shift (translate _ _ _ _ _) (translate _ _ _ _ _) hm he
  · intro l hl
    rw [List.nil_append,start,start]
    exact a l hl
  · intro l hl
    rw [List.nil_append,start]
    exact (b l hl).2
  · intro p hp
    have hs : [p].Sublist w := List.singleton_sublist.2 hp
    exact ⟨(b _ hs).1,(b _ hs).2,a _ hs⟩

#print axioms StripBound.dual_shift
#print axioms StripBound.marginalAt
#print axioms StripBound.recentered
#print axioms StripBound.recenter_step

end StripBound
end
