import TargetThinNull.Levels

/-! Only the unprojected dimension and cluster condition are used. There is no prescribed finite list of projected null labels. -/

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
variable {B I J : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {u : I → B} {z : J → B} {δ A Q M w : ℝ} {v : V} {f : Test} {U : Set Space}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Submodule ℂ E} {Y : ℕ → Submodule ℂ E} {P₀ : E →ₗ[ℂ] B}
variable {k : ℕ} {G : ℕ → Set V} {x R γ : ℕ → ℝ} {C : ℝ}

def supply (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (π : X.R →ₗ[ℂ] V) (σ : V → X.R)
    (S : ℕ → Word X.R → ℂ) (o : Ops V) (T : ℕ → Word V → ℂ) (W' : Word V → ℂ)
    (G : ℕ → Set V) (k : ℕ) (v : V) (f : Test) (U : Set Space) (L : List (Word V))
    (x R : ℕ → ℝ) : Prop :=
  ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B)
      (_ : FiniteDimensional ℂ B) (I : Type) (_ : Fintype I)
      (a u : I → B) (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E)
      (_ : FiniteDimensional ℂ E) (P₀ : E →ₗ[ℂ] B)
      (H : Submodule ℂ E) (Y : ℕ → Submodule ℂ E)
      (C A : ℝ) (γ : ℕ → ℝ),
    0 ≤ C ∧ 0 ≤ A ∧ Tendsto γ atTop (𝓝 0) ∧
    Submodule.span ℂ (Set.range a) ⊔ H.map P₀ = ⊤ ∧ (∀ i, u i - a i ∈ H.map P₀) ∧
    directions H Y ∧ (∀ᶠ q in atTop, Module.finrank ℂ H ≤ Module.finrank ℂ (Y q)) ∧
    ∀ᶠ q in atTop, columns X c β φ ψ π σ S o T W' L (lower G k U)
      v f u P₀ (Y q) ((k : ℝ)/2) A (R q) (slow C (x q)) (γ q)

def all_tests (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (π : X.R →ₗ[ℂ] V) (σ : V → X.R)
    (S : ℕ → Word X.R → ℂ) (o : Ops V) (T : ℕ → Word V → ℂ) (W' : Word V → ℂ)
    (G : ℕ → Set V) (x R : ℕ → ℝ) : Prop :=
  ∀ k ≥ 10, ∀ v ∈ G k, ∀ (f : Test) (U : Set Space), HasCompactSupport f →
    IsOpen U → IsCompact (closure U) → above U → tsupport f ⊆ U →
    ∀ L : List (Word V), (∀ w ∈ L, usable G U w) →
      supply X c β φ ψ π σ S o T W' G k v f U L x R

theorem word_input (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (per : PeriodicLaws o (fun m => p (ψ m)) T) (lim : Limits T W')
    (r : ∀ v, π (σ v) = v)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W₀ w)
    (st : ∀ x, π (X.θ • x) = o.star (π x))
    (h : all_tests X c β φ ψ π σ S o T W' G x R) :
    TargetThinQuotient.input W' (thetaPlus o) G x R := by
  intro k hk v hv f U cf op cp ab s L us
  obtain ⟨B,b₁,b₂,b₃,I,i₀,b,u,E,e₁,e₂,e₃,P,H,Y,C,A,γ,p,d,t,span,ad,inc,dim,z⟩ :=
    h k hk v hv f U cf op cp ab s L us
  obtain ⟨y,_,eq⟩ := image_basis P H
  obtain ⟨δ,tδ,l⟩ := measured_levels hc hS hW grow hp hN a per lim r hl st
    cp ab us s inc dim y t z
  refine ⟨B,b₁,b₂,b₃,I,Fin (Module.finrank ℂ (H.map P)),i₀,inferInstance,
    u,u,fun j => P (y j),C,A,δ,p,d,tδ,?_,?_,l⟩
  · rw [eq]
    exact adjust span ad
  · intro j
    rw [sub_self]
    exact Submodule.zero_mem _

end
end TargetThinNull

#print axioms TargetThinNull.supply
#print axioms TargetThinNull.all_tests
#print axioms TargetThinNull.word_input
