import TargetBareSeeds.Tests
import TargetBareSeeds.Control
import TargetBareDifferences.Family

/-! Summation by parts and passage to a fixed smooth derivative in a specified slot. Only the lower word is assumed bounded. -/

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
variable {m : ℕ} {v : Bare} {u w : Word Y.R} {f : Test}

def positionBound (Y : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (m : ℕ) (u w : Word Y.R) (x : Y.R) : Prop :=
  ∀ t, Separate (p m) (u ++ (x,t) :: w) →
    bounded (fun n => Y.value c β m n (u ++ (x,t) :: w))

theorem neg_test (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (Y : RawArray p N Z) (β : ℕ → ℕ → ℝ) (m n : ℕ)
    (u w : Word Y.R) (r : Y.R) (f : Test) :
    Y.value c β m n (u ++ (r,-f) :: w) = -Y.value c β m n (u ++ (r,f) :: w) := by
  obtain ⟨k,i,v,g,eq⟩ := TargetBareDifferences.ordered u w
  let K : Fin k → Set Space := fun _ => Set.univ
  have hg : Fits K g := fun _ => Set.subset_univ _
  have hK : IsClosed (K i) := isClosed_univ
  let F := slot _ (Function.update v i r) g i (arrayNode c p N β Z Y hc hp m n k K) hg hK
  let t : CutoffProof.supported (K i) :=
    ⟨f,(CutoffProof.mem_supported hK _).mpr (Set.subset_univ _)⟩
  rw [← eq r (-f),← eq r f]
  exact map_neg F t

theorem value_move (h : IsBare Y (family p N F) κ) (hp : ∀ i, 0 < p i)
    (m n : ℕ) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (u w : Word Y.R) (v : Bare) (f : Test) (i : Fin 4) :
    Y.value c β m n (u ++ (κ (D i v),f) :: w) =
      Y.value c β m n (u ++ (κ v,centralDiffQuot
        (EuclideanSpace.single i 1) (p m / N m n) f) :: w) := by
  refine rawArray_bare_central_difference h c β m n (hp m) i v (D i v) ?_ u w f
  exact fun U => congrFun (TargetBareDifferences.fixed_sites TargetBareDifferences.depth
    (N := N m n) 0 (N m n / (2 * p m) : ℝ) (mixtures F m n) i v) U

theorem value_lower (h : IsBare Y (family p N F) κ)
    (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (b : positionBound Y c β m u w (κ v))
    (sep : Separate (p m) (u ++ (κ v,f) :: w)) (i : Fin 4) :
    close (fun n => Y.value c β m n (u ++ (κ (D i v),f) :: w))
      (fun n => Y.value c β m n (u ++ (κ v,lower i f) :: w)) := by
  obtain ⟨k,j,r,g,eq⟩ := TargetBareDifferences.ordered u w
  have a := fun (n k : ℕ) => arrayNode c p N β Z Y hc hp m n k
  rw [← eq (κ v) f] at sep
  have hb : ∀ t, Separate (p m) (word (Function.update r j (κ v))
      (Function.update (Function.update g j f) j t)) →
      bounded (fun n => Y.value c β m n (word (Function.update r j (κ v))
        (Function.update (Function.update g j f) j t))) := by
    simpa only [Function.update_idem,eq,positionBound] using b
  let a' : ℕ → ℝ := fun n => p m / N m n
  have ha : Tendsto a' atTop (𝓝 0) := tendsto_const_nhds.div_atTop hN
  have hq := quotient a sep j hb ha (fun _ => div_pos (hp m) (by positivity)) i
  simp only [Function.update_self,Function.update_idem,eq] at hq
  simpa only [value_move h hp] using hq

end
end TargetBareSeeds

#print axioms TargetBareSeeds.positionBound
#print axioms TargetBareSeeds.neg_test
#print axioms TargetBareSeeds.value_move
#print axioms TargetBareSeeds.value_lower
