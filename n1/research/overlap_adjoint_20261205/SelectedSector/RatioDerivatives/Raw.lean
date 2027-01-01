import RatioDerivatives.Germs

/-! Both the coefficient and the exponent use the same envelope for all raw orders. At the specified origin the remaining weight is exactly one. -/
namespace XuGap.RatioDerivatives
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ColumnWeights (project)
open PhysicalWindows (Coordinate cell distance roster radius)
open LocalRows (tau)
open SourceWeights (moment)
open WeightedWindows (windowRate shell budget)
open OrderedLinks (Actual ordered slots evaluate regular successive)
open WickJets (priced)
open Matrix Filter Topology
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open RatioSupport (uniform separation start)
open scoped ContDiff
variable {m l n N P : ℕ} [NeZero l] [NeZero m]
    {o : ActualNativeFaceSelectorBall851.Site m}
    {g g₀ c t D W ρ μ M B T R K : ℝ} {β : ℂ}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
variable {I : Type} {O : NativeWindowRoster (Coordinate (l*m))}
    {σ α D₀ : ℝ} (loc : I ↪ Coordinate (l*m))
    {p : RatioLabel (Coordinate (l*m)) I → ℝ}
    {U : (Fin n → ℝ) → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {j : (Fin n → ℝ) → Coordinate (l*m) → ℝ}

def Estimate (N P : ℕ) (o : ActualNativeFaceSelectorBall851.Site m)
    (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (β : ℂ) (g : ℝ) (loc : I ↪ Coordinate (l*m)) (p : RatioLabel (Coordinate (l*m)) I → ℝ) :=
  ∀ q, let A := tau P o (project (loc (start q)))
       Controlled N V h A ((p q)^2) (fun Z => ratioCoefficient (Y Z) O (a Z) β g loc q) ∧
       ∀ z, Controlled N V h A ((p q)^2*(1+((ratioEndpoints q).map fun i => (z i)^2).sum))
         (fun Z => ratioExponent (Y Z) O (a Z) β g loc z q)

theorem raw (e : U =ᶠ[𝓝 0] (Y ∘ ordered (slots h) V 1))
    (f : j =ᶠ[𝓝 0] (a ∘ ordered (slots h) V 1))
    (v : Inputs N 0 t D (fun i => tau P o (project i)) (distance l m (AxialCopies.center l))
      σ R M B T U j O) (hc : 0 < c) (h0 : 0 < g₀) (hg : c*g₀ ≤ g)
    (hβ : ‖β*(g:ℂ)^2‖ ≤ D₀) (hs : g₀⁻¹ * Real.exp (-(σ/50)*R) ≤ 1) :
    Estimate N P o V h Y a O β g loc (fun q => multiplier N D *
      uniform (cell l m (AxialCopies.center l)) loc σ R D₀ c M B T q) := by
  intro q A
  have b := absorb v.rate (v.weight (loc (start q)))
    (price (cell l m (AxialCopies.center l)) loc v hc h0 hg hβ hs q)
  refine ⟨⟨_,?_,b⟩,fun z => ⟨_,?_,exponent loc q z b⟩⟩ <;>
    filter_upwards [e,f] with w ew fw <;> simp only [Function.comp_apply,ew,fw]

theorem centered {q : RatioLabel (Coordinate (l*m)) I} (le : n ≤ N)
    (u : Estimate N P (cell l m (AxialCopies.center l) (loc (start q))) V h Y a O β g loc p) :
    let F := fun Z => ratioCoefficient (Y Z) O (a Z) β g loc q
    regular 1 F h V ∧ ‖successive 1 F h V‖ ≤ (p q)^2 ∧
    ∀ z, let G := fun Z => ratioExponent (Y Z) O (a Z) β g loc z q
         regular 1 G h V ∧ ‖successive 1 G h V‖ ≤
           (p q)^2*(1+((ratioEndpoints q).map fun i => (z i)^2).sum) := by
  have b := (u q).1.bound le
  rw [origin,one_pow,one_mul] at b
  refine ⟨b.1,b.2,fun z => ?_⟩
  have e := ((u q).2 z).bound le
  rw [origin,one_pow,one_mul] at e
  exact e

end
end XuGap.RatioDerivatives
#print axioms XuGap.RatioDerivatives.Estimate
#print axioms XuGap.RatioDerivatives.raw
#print axioms XuGap.RatioDerivatives.centered
