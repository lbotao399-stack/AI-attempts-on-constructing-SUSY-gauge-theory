import TargetThinRows.Bundles

/-! Recover the original sparse array inputs without altering any lower-dimensional test, quotient map, or period. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull TargetThinRank
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : X.R →ₗ[ℂ] V} {σ : V → X.R} {o : Ops V}
  {S' : ℕ → Word V → ℂ} {W' : Word V → ℂ} {P' : Word V → Prop} {L' : List (Word V)}

theorem raw_of_priced (hc : IsCutoff c) {G : ℕ → Set V}
    (h : pricedSparse X c β φ ψ π σ S o S' W' W₀ G) :
    rawSparse X c β φ ψ π σ S o S' W' W₀ G := by
  intro k hk v hv f U cf op cp ab s L us
  obtain ⟨B,b₁,b₂,b₃,I,i₀,a,u,E,e₁,e₂,e₃,P,I₁,t,J,J₀,j₀,b,ρ,D,F₀,
    ν,Y,C,A,x,R,p₁,d,g,span,ad,st,ht,sh,free,z⟩ :=
    h k hk v hv f U cf op cp ab s L us
  obtain ⟨Q,H,hH,tri,err,src⟩ := assemble hc st ht
  exact ⟨B,b₁,b₂,b₃,I,i₀,a,u,E,e₁,e₂,e₃,P,I₁,t,J,J₀,j₀,b,ρ,D,F₀,
    ν,(fun k => (Y k).ground),(fun k => (Y k).upper),Q,(fun k => (Y k).lift),
    H,C,A,x,R,p₁,d,g,span,ad,hH,tri,err,src,sh,free,z⟩

end
end TargetThinRows

#print axioms TargetThinRows.raw_of_priced
