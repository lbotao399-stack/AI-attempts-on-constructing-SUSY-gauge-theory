import TargetBareSeeds.Packet
import TargetBareSeeds.Witness

/-! Certificates can be concatenated. In particular one can keep a specified defect literally between two independently differentiated spectator lists. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareTransport
open TargetBareDifferences (D code family family_path family_reference Seeds)
open TargetBareClover (mixtures reference)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
  {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {F : Seeds}
variable (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ)
open TargetBareDifferences (Axis Path)
variable {m : ℕ} {u w : Word Y.R} {f : Test}
variable {q q' : Packet X.R Y.R}
def Approved (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ)
    (q : Packet X.R Y.R) := ∀ e ∈ q, Represents h k e.1.1 e.2

theorem Approved.append (a : Approved h k q) (b : Approved h k q') :
    Approved h k (q ++ q') := by
  intro e he
  exact (List.mem_append.mp he).elim (a e) (b e)

theorem forward (w : Word Y.R) : Approved h k (dataOf (terms h k) w) := by
  intro e he
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp he
  exact terms_valid h k t.1

theorem backward (w : Word Y.R) : Approved h k (dataOf (duals h k) w) := by
  intro e he
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp he
  exact duals_valid h k t.1

def defect (X : RawArray p N Z) (ι : Bare →ₗ[ℂ] X.R)
    (a : Field → ℂ) := X.b a - ι (reference a)

def singleDefect (X Y : RawArray p N Z) (ι : Bare →ₗ[ℂ] X.R) (κ : Bare →ₗ[ℂ] Y.R)
    (a : Field → ℂ) (f : Test) : Packet X.R Y.R :=
  [((defect Y κ a,f),[(defect X ι a,[])])]

theorem hold_defect (a : Field → ℂ) (f : Test) : Approved h k (singleDefect X Y ι κ a f) := by
  intro e he
  obtain rfl := List.mem_singleton.mp he
  intro c β m hc _ _
  exact defect_column h k hc β m a

theorem expand_defect (a : Field → ℂ) (f : Test) :
    expand (singleDefect X Y ι κ a f) = [[(defect X ι a,f)]] := rfl

theorem body_defect (a : Field → ℂ) (f : Test) :
    body (singleDefect X Y ι κ a f) = [(defect Y κ a,f)] := rfl

theorem push_one (u : Word X.R) (r : X.R) (f : Test) (w : Word Y.R) :
    words (embedSeed h k) (u ++ [(r,f)]) ++ w =
      words (embedSeed h k) u ++ (embedSeed h k r,f) :: w := by
  simp [words]

end
end TargetBareSeeds

#print axioms TargetBareSeeds.Approved
#print axioms TargetBareSeeds.Approved.append
#print axioms TargetBareSeeds.forward
#print axioms TargetBareSeeds.backward
#print axioms TargetBareSeeds.defect
#print axioms TargetBareSeeds.singleDefect
#print axioms TargetBareSeeds.hold_defect
#print axioms TargetBareSeeds.expand_defect
#print axioms TargetBareSeeds.body_defect
#print axioms TargetBareSeeds.push_one
