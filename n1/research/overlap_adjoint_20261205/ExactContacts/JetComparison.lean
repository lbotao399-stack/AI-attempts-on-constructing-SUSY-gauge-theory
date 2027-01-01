import ExactContacts.JetRows

/-!
# The exact cross-period comparison

The choices of the two sets of independent rows can be made
separately. The only assertion about both tori is solvability
of the finite matrix equation on each level.
-/

noncomputable section
open Filter Module GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi
namespace ExactContacts.Jet

variable {P : Programme} {X : Auxiliary P}

def Comparison (X : Auxiliary P) : Prop :=
  ∀ (s : Selection P.R) (q e : ℕ → ℕ), EnergyZero (P.limit s).T →
    StrictMono q → StrictMono e → Converges X s q e → Matrices X s q e

theorem matrices_of_transfer (t : Transfers X) (z : MassZero X) : Comparison X := by
  intro s q e a b c h n
  obtain ⟨A,α⟩ := large_limit X s q e b c h z n
  obtain ⟨B,β⟩ := small_limit X s q e h n
  obtain ⟨m,r,u,U⟩ := basis_rows A
  obtain ⟨k,p,v,V⟩ := basis_rows B
  refine ⟨A,B,α,β,m,r,k,p,u,v,U,V,(criterion U V).mp ?_⟩
  intro x d w
  apply (β.zero_iff w x).mpr
  exact t s q e a b c h x.val (fun l r f g =>
    (α.zero_iff ⟨l,r,f,g⟩ x).mp (d _)) w.left w.right w.test w.allowed

theorem transfer_of_matrices (c : Comparison X) : Transfers X := by
  intro s q e z f g h V d l w t r
  obtain ⟨n,u⟩ := OneMap.exists_dim V
  obtain ⟨A,B,α,β,_,_,_,_,_,_,a,b,m⟩ := c s q e z f g h n
  refine (β.zero_iff ⟨l,w,t,r⟩ ⟨V,u⟩).mp ((criterion a b).mpr m _ ?_ _)
  intro i
  exact (α.zero_iff i _).mpr (d i.left i.right i.test i.allowed)

theorem matrix_iff (r : Regular X.R0) (z : MassZero X) :
    Recon.NullOnP X ↔ Comparison X :=
  (null_iff X r).trans ⟨fun t => matrices_of_transfer t z,transfer_of_matrices⟩

theorem massless_iff (r : Regular X.R0) (z : P.tr.Massless) :
    Recon.NullOnP X ↔ Comparison X :=
  matrix_iff r (massZero_of_massless z)

end ExactContacts.Jet
