import LocalBounds.PrimitiveLocal

/-!
# Strict Wilson data using the same witnesses on every energy band

The inward M identity is needed on all positive cuts. The remaining
two inward identities are kept on the original low-energy filter.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient Spectral
open Continuum (Ops)
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul
open Continuum (Sector Motion Generators PointFamily Charges hookTests Packet)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] UniformGradient.Op H}

local notation "lo" => 𝓝[>] (0:ℝ)
variable {Ω A B I Y E T W J O : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T] [Module ℂ T]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    {D₀ : AngularExpansion Ω A B} {P : Separated I Y} {S : DottedSpin Y Z}
    {R₀ : RotationFields Y} {A' : RotationTests T} {φ : T →ₗ[ℂ] Y →ₗ[ℂ] W}
    {K : Momentum → UnitGradient D₀ S P E} {fp : FinitePart}
    {u : Fin 2 → ℂ} {L : PointBoost R₀.q} {shell : RotationShell R₀ A' φ J}

def Compose.weightedExpansion (spin : SL2 → H ≃ₗᵢ[ℂ] H) (T W J O : Type*) [AddCommGroup T] [Module ℂ T]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
    (K : Momentum → UnitGradient D₀ S P E) (fp : FinitePart)
    (cut : Momentum → ℝ → E →L[ℂ] UniformGradient.Op H) (ξ : ℂ)
    (z : Z) (w : Momentum) (x : ℕ → ℝ → physicalSite q z w) (X Y₁ : E) : Prop :=
  ∃ (R₀ : RotationFields Y) (A' : RotationTests T) (φ : T →ₗ[ℂ] Y →ₗ[ℂ] W)
    (u : Fin 2 → ℂ) (L : PointBoost R₀.q) (shell : RotationShell R₀ A' φ J)
    (d : DottedFrame S z R₀.q) (C : CollisionDescent (K w) fp d u L shell)
    (G : AngularMotion D₀ (K w).N z (R₀.along u) R₀.q)
    (U : WilsonWord O) (B₀ : WilsonWord E) (j : Y →ₗ[ℂ] O)
    (out : ℝ → O →L[ℂ] UniformGradient.Op H),
    C.ξ = ξ ∧ X = collisionEven C G B₀ ∧ Y₁ = collisionHigh (K w) d ∧
    (∀ᶠ t in atTop, (∑ k, U.c k t • U.O k) =
      j ((∑ i, u i • (C.U i).localSum () t) + G.U.localSum (D₀.ev (K w).w) t)) ∧
    (∃ (c : ℝ) (d : ℕ), 0 ≤ c ∧ ∀ e, 0 < e → ‖cut w e‖ ≤ c * (1+e)^d) ∧
    pointExpansion spin F (rayAxis z) 2
      (fun e => cut w e ((K w).i C.primitive + (K w).i (G.primitive fp (K w).w))) ∧
    (∀ e, 0 < e → ∀ t, 0 ≤ t → cut w e (B₀.field t) = inwardM x e t) ∧
    (∀ᶠ e : ℝ in lo, ∀ he : e ∈ Ioc (0:ℝ) 1,
      let a := K w
      let L₁ := cut w e
      (∀ y ∈ ({S.fundamental a.v z, a.angular fp z, d.higher a.v} : Set Y),
        out e (j (R₀.along u y)) = bareP g he.1.le z (L₁ (a.i y))) ∧
      (∀ y ∈ ({C.primitive, G.primitive fp a.w} : Set Y),
        out e (j (R₀.q y)) = bareQ q he.1.le z (L₁ (a.i y))) ∧
      (∀ᶠ t in atTop, out e (U.field t) = inwardU x e t) ∧
      (∀ t, 0 ≤ t → L₁ ((a.ray z).field t) = inwardN x e t))

variable (spin : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, spin 1 v = v) (mul : ∀ h k v, spin (h*k) v = spin h (spin k v))
    (strong : ∀ v, Continuous (fun h => spin h v))
    (motion : ∀ h x v, m.U x (spin h v) = spin h (m.U (spinTest h x) v))

include unit mul strong motion in
theorem Compose.weighted_expansion {L₀ : Finset UniformGradient.Chart} {ξ : ℂ}
    (loc : F.Local g q.positive hookTests) (p : Probe L₀)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents F ℓ v x)
    (hb : F.parity (ℓ 3) = false)
    (ps : F.parity (ℓ 3) = F.parity (ℓ 0)) (pa : F.parity (ℓ 2) = F.parity (ℓ 1))
    (wt : siteWeights spin F p ℓ)
    {cut : Momentum → ℝ → E →L[ℂ] UniformGradient.Op H} {X Y₁ : E}
    (h : weightedExpansion spin T W J O K fp cut ξ p.spinor p.w x X Y₁) :
    expansionAt T W J O K fp cut ξ p.spinor p.w x X Y₁ ∧
    ∃ (Z₀ : ℕ → Ops D) (b c : ℝ) (n : ℕ), wholeBounds s Z₀ c n ∧
      (∀ i, LinePoly F g q.positive (diamond 0 b) false (Z₀ i)) ∧
      wordBoost spin (rayAxis p.spinor) 2 Z₀ ∧
      (fun e => cut p.w e X) =ᶠ[lo] wordValue s Z₀ := by
  obtain ⟨R₀,A',φ,u,L,shell,d,C,G,U,B₀,j,out,hξ,rfl,rfl,hm,cost,pt,raw,he⟩ := h
  constructor
  · refine ⟨R₀,A',φ,u,L,shell,d,C,G,U,B₀,j,out,hξ,rfl,rfl,hm,?_⟩
    filter_upwards [he] with e h
    intro a
    obtain ⟨hp,hq,hu,hn⟩ := h a
    exact ⟨hp,hq,hu,hn,raw e a.1⟩
  · obtain ⟨n,hn⟩ := primitive_local q spin unit mul strong motion loc p hx hb ps pa wt
      (cut p.w) cost fp B₀ _ pt raw
    obtain ⟨Z₀,c,hc,hz,hw,eq⟩ := local_limits_word g q.positive spin hn
    exact ⟨Z₀,2,c,n,hc,hz,hw,Eventually.mono self_mem_nhdsWithin fun e he => eq e he⟩

#print axioms XuGap.Compose.weighted_expansion
end XuGap
