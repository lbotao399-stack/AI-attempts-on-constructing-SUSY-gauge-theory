import TargetThinNull.Images

/-! A spectator in the quotient is tested with its chosen section. Coefficient choices may depend on that spectator. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : X.R →ₗ[ℂ] V} {σ : V → X.R} {o : Ops V}
  {T : ℕ → Word V → ℂ} {W' : Word V → ℂ} {P : Word V → Prop} {L : List (Word V)}

def frontTest (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (π : X.R →ₗ[ℂ] V) (σ : V → X.R)
    {l : ℕ} (D : Fin l → SumOf X.R) (b : Fin l → ℂ) : Prop :=
  ∀ q : Word V, Disjoined q →
    (∀ t ∈ imageRow π (combination b D), Disjoined (t.2 ++ q)) →
      trial X c β φ ψ D b (q.map fun e => (σ e.1,e.2))

theorem project_front (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (r : ∀ v, π (σ v) = v) (hl : ∀ w : Word X.R, Disjoined w →
      W' (w.map fun e => (π e.1,e.2)) = W₀ w)
    {l : ℕ} {D : Fin l → SumOf X.R} {b : Fin l → ℂ}
    (h : frontTest X c β φ ψ π σ D b) :
    nullAt W' (imageRow π (combination b D)) := by
  intro q d a
  let w : Word X.R := q.map fun e => (σ e.1,e.2)
  have pr : w.map (fun e => (π e.1,e.2)) = q := by simp [w,Function.comp_def,r]
  have dw : Disjoined w := unproject π w (by rwa [pr])
  have e : ∀ t ∈ combination b D, Disjoined (t.2 ++ w) := by
    intro t ht
    apply unproject π
    rw [List.map_append,pr]
    exact a _ (List.mem_map_of_mem (f := fun t : ℂ × Word X.R =>
      (t.1,t.2.map fun x => (π x.1,x.2))) ht)
  have hq := hl w dw
  rw [pr] at hq
  rw [← image_extend r,read_image hl,read_image hl,hq]
  · exact eliminate hc hS hW grow dw e (h q d a)
  · intro t ht
    exact ⟨fun u hu => (e t ht).1 _ (List.mem_append_left _ hu),
      (List.pairwise_append.mp (e t ht).2).1⟩
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact e u hu

end
end TargetThinNull

#print axioms TargetThinNull.frontTest
#print axioms TargetThinNull.project_front
