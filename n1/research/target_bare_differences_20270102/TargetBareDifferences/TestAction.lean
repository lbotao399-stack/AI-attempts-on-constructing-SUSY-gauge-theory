import TargetBareDifferences.Linearity
import TargetBareDifferences.Insertion

/-! The action on tests, with a literal prefix and suffix. The factor to be differentiated need not be a target. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetReconstruction.Bounds (word disjoined_word InSpace)
open TargetReconstruction.Bounds.Diagonal (fits_update)
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}

def diffTest (μ : Fin 4) (f : Test) : Test := partialDeriv (EuclideanSpace.single μ 1) f

def slotLinear (U : Word V → ℂ) : Prop :=
  ∀ (a b : Word V) (t : Test) (x : V), Disjoined (a ++ (x,t) :: b) →
    ∃ L : V →ₗ[ℂ] ℂ, ∀ v, L v = U (a ++ (v,t) :: b)

def moves (U : Word V → ℂ) (d : Fin 4 → V →ₗ[ℂ] V) : Prop :=
  ∀ (a b : Word V) (t : Test) (x : V), Disjoined (a ++ (x,t) :: b) →
    ∀ μ v, U (a ++ (d μ v,t) :: b) = -U (a ++ (v,diffTest μ t) :: b)

theorem ordered_linear
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hp' : Tendsto p atTop atTop)
    (hψ : StrictMono ψ) (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w) (onto : Function.Surjective π) :
    slotLinear W' := by
  intro a b t x ht
  obtain ⟨k,i,u,g,eq⟩ := ordered a b
  rw [← eq x t] at ht
  have H (z : ℂ) (v w : V) :
      W' (a ++ (z • v + w,t) :: b) = z * W' (a ++ (v,t) :: b) + W' (a ++ (w,t) :: b) := by
    simpa only [eq] using projected_slot hc hp hp' hψ hS hW hl onto u _
      (disjoint_supports ht) i z v w
  let L : V → ℂ := fun v => W' (a ++ (v,t) :: b)
  have lin : IsLinearMap ℂ L := by
    constructor
    · intro v w
      simpa only [L,one_smul,one_mul] using H 1 v w
    · intro z v
      have h0 : L 0 = L 0 + L 0 := by
        simpa only [L, one_smul, one_mul, add_zero] using H 1 0 0
      have hz : L (z • v) = z * L v + L 0 := by
        simpa only [L,add_zero] using H z v 0
      rw [add_eq_left.mp h0.symm, add_zero] at hz
      exact hz
  exact ⟨IsLinearMap.mk' L lin, fun _ => rfl⟩

theorem move_lift
    (h : IsBare X mix ι) (null : NullReference X ι c β ref)
    (B : BareCentralDiff p N mix)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w)
    {s : V →ₗ[ℂ] Pair} (hs : lifts X ι π s) :
    moves W' (action π ι ref B.D s) := by
  intro a b t x ht μ v
  obtain ⟨k,i,u,g,eq⟩ := ordered a b
  rw [← eq x t] at ht
  have r := from_lift h null B hc hp hN hp' hφ hψ hS hW hl hs k i μ
    (Function.update u i v) _ (disjoint_supports ht)
  simpa only [Function.update_self, Function.update_idem,eq,diffTest] using r

end
end TargetBareDifferences

#print axioms TargetBareDifferences.diffTest
#print axioms TargetBareDifferences.slotLinear
#print axioms TargetBareDifferences.moves
#print axioms TargetBareDifferences.ordered_linear
#print axioms TargetBareDifferences.move_lift
