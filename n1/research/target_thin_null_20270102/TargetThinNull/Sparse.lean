import TargetThinNull.Supply
import TargetThinNull.Diagonal

/-! Extract an interior sequence after the stage, field and finite spectator list have been fixed. The physical cutoff and period selectors stay fixed. -/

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

def sparse (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (π : X.R →ₗ[ℂ] V) (σ : V → X.R)
    (S : ℕ → Word X.R → ℂ) (o : Ops V) (T : ℕ → Word V → ℂ) (W' : Word V → ℂ)
    (G : ℕ → Set V) : Prop :=
  ∀ k ≥ 10, ∀ v ∈ G k, ∀ (f : Test) (U : Set Space), HasCompactSupport f →
    IsOpen U → IsCompact (closure U) → above U → tsupport f ⊆ U →
    ∀ L : List (Word V), (∀ w ∈ L, usable G U w) →
  ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B)
      (_ : FiniteDimensional ℂ B) (I : Type) (_ : Fintype I)
      (a u : I → B) (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E)
      (_ : FiniteDimensional ℂ E) (P₀ : E →ₗ[ℂ] B)
      (H : Submodule ℂ E) (Y : ℕ → Submodule ℂ E)
      (C A : ℝ) (x R : ℕ → ℝ),
    0 ≤ C ∧ 0 ≤ A ∧ growth x R ∧
    Submodule.span ℂ (Set.range a) ⊔ H.map P₀ = ⊤ ∧ (∀ i, u i - a i ∈ H.map P₀) ∧
    directions H Y ∧ (∀ᶠ q in atTop, Module.finrank ℂ H ≤ Module.finrank ℂ (Y q)) ∧
    ∀ δ : ℝ, 0 < δ → ∃ᶠ q in atTop, columns X c β φ ψ π σ S o T W' L (lower G k U)
      v f u P₀ (Y q) ((k : ℝ)/2) A (R q) (slow C (x q)) δ

theorem original_of_sparse (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (per : PeriodicLaws o (fun m => p (ψ m)) T) (lim : Limits T W')
    (r : ∀ v, π (σ v) = v)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W₀ w)
    (st : ∀ x, π (X.θ • x) = o.star (π x))
    (h : sparse X c β φ ψ π σ S o T W' G) :
    original W' (thetaPlus o) G := by
  intro k hk v hv f U cf op cp ab s L us
  obtain ⟨B,b₁,b₂,b₃,I,i₀,b,u,E,e₁,e₂,e₃,P,H,Y,C,A,x,R,p,d,t,span,ad,inc,dim,z⟩ :=
    h k hk v hv f U cf op cp ab s L us
  obtain ⟨y,_,eq⟩ := image_basis P H
  obtain ⟨τ,tτ,m⟩ := diagonal hc hS hW grow hp hN a per lim r hl st
    cp ab us s inc dim y z
  have gr : growth (x ∘ τ) (R ∘ τ) := by
    obtain ⟨tx,c₀,pc,large⟩ := t
    exact ⟨tx.comp tτ,c₀,pc,tτ.eventually large⟩
  rw [← eq] at span ad
  obtain ⟨F,pF,price⟩ := quantitative (oriented per lim) ab cf s us gr p d
    tendsto_one_div_add_atTop_nhds_zero_nat span ad
    (Eventually.of_forall fun i => ⟨by positivity,m i⟩)
  refine ⟨F,R ∘ τ,growth_large gr,?_⟩
  filter_upwards [price,(growth_large gr).eventually (eventually_ge_atTop 1)] with i l ge
  obtain ⟨D,uD,bD⟩ := l
  exact ⟨D,uD,fun w hw => (bD w hw).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ge (by norm_num)) pF)⟩

end
end TargetThinNull

#print axioms TargetThinNull.sparse
#print axioms TargetThinNull.original_of_sparse
