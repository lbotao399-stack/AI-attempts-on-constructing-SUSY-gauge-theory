import TargetGenerationSeeds.AtSites

/-! The four centered differences act on a bare insertion with its own lift in that slot. An arbitrary linear section is allowed everywhere else. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetGenerationWords TargetBareDifferences
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
variable {F : Seeds} {A : ℕ → Set V} {M : Submodule ℂ V} {L : Bare →ₗ[ℂ] V}
  {s : V →ₗ[ℂ] TargetBareDifferences.Pair} {D' : Fin 4 → V →ₗ[ℂ] V}
theorem exact_bare_move
    (h : IsBare X mix ι) (null : NullReference X ι c β ref)
    (B : BareCentralDiff p N mix)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    (hs : lifts X ι π s)
    (x : Bare) (i : Fin 4) (u w : Word V) (f : Test)
    (d : Disjoined (u ++ (π (ι x),f) :: w)) :
    W' (u ++ (π (ι (B.D i x)),f) :: w) = -W' (u ++ (π (ι x),diffTest i f) :: w) := by
  obtain ⟨k,j,r,g,t⟩ := ordered u w
  rw [← t _ f] at d
  let y := Function.update r j (π (ι x))
  let R := Function.update (fun t => X.b (s (r t)).1 + ι (s (r t)).2) j (ι x)
  have hr : ∀ b, π (R b) = y b := by
    intro b
    by_cases hj : b = j
    · subst b
      simp [R,y]
    · simp [R,y,hj,hs (r b)]
  have E := one_insertion h null B hc hp hN hp' hφ hψ hS hW hl j i y _
    (disjoint_supports d) R hr 0 x (by simp [R])
  simpa only [y,map_zero,zero_add,Function.update_idem,Function.update_self,t,diffTest] using E

theorem same_derivative (a : Words.SmearedLaws W')
    (h : IsBare X mix ι) (null : NullReference X ι c β ref)
    (B : BareCentralDiff p N mix)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    (hs : lifts X ι π s)
    (x : Bare) (i : Fin 4) :
    π (ι (B.D i x)) - action π ι ref B.D s i (π (ι x)) ∈ invisible a := by
  apply (same a).mpr
  intro u w f d
  rw [exact_bare_move h null B hc hp hN hp' hφ hψ hS hW hl hs x i u w f (same_place d _),
    move_lift h null B hc hp hN hp' hφ hψ hS hW hl hs u w f _ d i (π (ι x))]

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.exact_bare_move
#print axioms TargetGenerationSeeds.same_derivative
