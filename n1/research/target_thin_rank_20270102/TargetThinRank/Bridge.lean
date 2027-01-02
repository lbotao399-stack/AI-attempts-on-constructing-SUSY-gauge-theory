import TargetThinRank.Inputs

/-! Supply the sparse measurements on the same array as the fitted equations. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : X.R →ₗ[ℂ] V} {σ : V → X.R} {o : Ops V}
  {S' : ℕ → Word V → ℂ} {W' : Word V → ℂ} {P' : Word V → Prop} {L' : List (Word V)}

theorem sparse_of_raw (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hφ : StrictMono φ) {G : ℕ → Set V}
    (h : rawSparse X c β φ ψ π σ S o S' W' W₀ G) :
    sparse X c β φ ψ π σ S o S' W' G := by
  intro k hk v hv f U cf op cp ab s L us
  obtain ⟨B,b₁,b₂,b₃,I,i₀,a,u,E,e₁,e₂,e₃,P,I₁,t,J,J₀,j₀,b,ρ,D,F₀,
    ν,C₁,U₁,P₁,L₁,B₁,C,A,x,R,p₁,d,g,span,ad,pos,tri,err,src,sh,free,z⟩ :=
    h k hk v hv f U cf op cp ab s L us
  have dim := dimension hc hp hN hφ hS hW grow pos tri err src sh free
  refine ⟨B,b₁,b₂,b₃,I,i₀,a,u,E,e₁,inferInstance,e₃,P,common F₀,
    transported ρ (nullSpace W₀ t),C,A,x,R,p₁,d,g,span,ad,field_directions sh,?_,?_⟩
  · apply Eventually.of_forall
    intro q
    rw [same_rank,dim,free]
  intro δ hδ
  exact (z δ hδ).mono fun _ b' =>
    registered_columns hc hp hN hφ hS hW grow pos tri err src sh free b'

end
end TargetThinRank

#print axioms TargetThinRank.sparse_of_raw
