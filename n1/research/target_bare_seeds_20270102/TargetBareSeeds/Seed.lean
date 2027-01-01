import TargetBareDifferences.Root

/-! A single linear inclusion of the undifferentiated labels. It preserves the exact original physical product before the normalized expectation. -/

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
def embedded (Y : RawArray p N Z) (κ : Bare →ₗ[ℂ] Y.R) : Input →ₗ[ℂ] Y.R :=
  Y.b.coprod (κ.comp (code []))

theorem seed_kernel (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ) :
    LinearMap.ker (X.b.coprod ι) ≤ LinearMap.ker (embedded Y κ) := by
  rintro ⟨u,v⟩ e
  rw [LinearMap.mem_ker,LinearMap.coprod_apply,h.direct] at e
  rw [LinearMap.mem_ker,embedded,LinearMap.coprod_apply,LinearMap.comp_apply,k.direct]
  exact ⟨e.1,by rw [e.2,map_zero]⟩

def embedSeed (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ) :
    X.R →ₗ[ℂ] Y.R :=
  ((LinearMap.ker (X.b.coprod ι)).liftQ (embedded Y κ) (seed_kernel h k)).comp
    ((X.b.coprod ι).quotKerEquivOfSurjective (covers h)).symm.toLinearMap

theorem embed_sum (u : Field → ℂ) (v : Bare) :
    embedSeed h k (X.b u + ι v) = Y.b u + κ (code [] v) := by
  let G := (X.b.coprod ι).quotKerEquivOfSurjective (covers h)
  change (LinearMap.ker (X.b.coprod ι)).liftQ (embedded Y κ) (seed_kernel h k)
    (G.symm (G (Submodule.Quotient.mk (u,v)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem embed_bare (v : Bare) : embedSeed h k (ι v) = κ (code [] v) := by
  simpa only [map_zero,zero_add] using embed_sum h k 0 v

theorem embed_target (u : Field → ℂ) : embedSeed h k (X.b u) = Y.b u := by
  simpa only [map_zero,add_zero] using embed_sum h k u 0

theorem embed_site (m n : ℕ) (r : X.R) (x : Lattice (N m n)) (U : GaugeField (N m n * 2)) :
    Y.Φ m n (embedSeed h k r) x U = X.Φ m n r x U := by
  obtain ⟨u,v,rfl⟩ := h.labels r
  have t := DFunLike.congr_fun (target_value X Y m n) u
  rw [LinearMap.comp_apply,LinearMap.comp_apply] at t
  rw [embed_sum,map_add,map_add,t]
  simp only [Pi.add_apply,h.field,k.field,family_path]
  rfl

theorem embed_word (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m n : ℕ) (w : Word X.R) :
    Y.value c β m n (words (embedSeed h k) w) = X.value c β m n w := by
  simp only [RawArray.value,words,List.map_map,Function.comp_def,X.parity,Y.parity,embed_site]

end
end TargetBareSeeds

#print axioms TargetBareSeeds.embedded
#print axioms TargetBareSeeds.seed_kernel
#print axioms TargetBareSeeds.embedSeed
#print axioms TargetBareSeeds.embed_sum
#print axioms TargetBareSeeds.embed_bare
#print axioms TargetBareSeeds.embed_target
#print axioms TargetBareSeeds.embed_site
#print axioms TargetBareSeeds.embed_word
