import TargetBareSeeds.LiftComparison

/-! Restriction to the original seed words is exact on the lattice itself. -/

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
theorem reflected_seed {v v' : Bare} (e : BareReflected v v') :
    BareReflected (code [] v) (code [] v') := by
  obtain ⟨τ,g⟩ := BareAdjoint.exists_adjoint
  apply (TargetBareDifferences.reflection_iff g _ _).mpr
  exact TargetBareDifferences.moved_embed TargetBareDifferences.reflected
    TargetBareDifferences.depth
      (TargetBareDifferences.moved_write TargetBareDifferences.reflected
        (TargetBareDifferences.adjoint_ok g) [] ((TargetBareDifferences.reflection_iff g _ _).mp e))

theorem embedded_adjoint (r : X.R) :
    embedSeed h k (X.θ • r) = Y.θ • embedSeed h k r := by
  obtain ⟨u,v,rfl⟩ := h.labels r
  obtain ⟨J,H,_⟩ := bareAdjointMap_of angleMatrix angleEntries angleGroup
  have e : BareReflected v (J v) := (H _ _).mpr rfl
  rw [smul_add,h.adjoint_target,h.adjoint _ _ e,embed_sum,embed_sum,smul_add,
    k.adjoint_target,k.adjoint _ _ (reflected_seed e)]

theorem embedded_star (w : Word X.R) :
    words (embedSeed h k) (starred X w) = starred Y (words (embedSeed h k) w) := by
  simp only [starred,words,List.map_reverse,List.map_map,Function.comp_def,conjugate,embedded_adjoint]

def comparison_down (P : Y.WordComparison c β m) : X.WordComparison c β m where
  β' := P.β'
  u := P.u
  M := P.M
  W t n w := P.W t n (words (embedSeed h k) w)
  close := by
    intro a w v hw hv ε he
    have eq (i : Fin a) : v i = starred X (w i) := starred_unique (X := X) (hv i)
    have hlist := P.close a (fun i => words (embedSeed h k) (w i))
      (fun i => words (embedSeed h k) (v i))
      (fun i => ⟨(separate _).mpr (hw i).1,(half _).mpr (hw i).2⟩)
      (fun i => by rw [eq,embedded_star]; exact reflected_word Y _) ε he
    simpa only [← append,embed_word] using hlist

include h k in
theorem comparison_iff (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : Tendsto (fun n => (N m n : ℝ)) atTop atTop) (hb : X.Bounded c β) :
    Nonempty (Y.WordComparison c β m) ↔ Nonempty (X.WordComparison c β m) :=
  ⟨Nonempty.map (comparison_down h k),Nonempty.map (comparison_up h k hc hp hN hb)⟩

end
end TargetBareSeeds

#print axioms TargetBareSeeds.reflected_seed
#print axioms TargetBareSeeds.embedded_adjoint
#print axioms TargetBareSeeds.embedded_star
#print axioms TargetBareSeeds.comparison_down
#print axioms TargetBareSeeds.comparison_iff
