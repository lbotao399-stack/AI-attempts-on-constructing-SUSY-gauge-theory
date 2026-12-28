import TubeProduct

/-! # Spectral transport on the intersection of the original and transformed bands -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

open Metric Compose UniformGradient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {d e r k : ℝ}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G]
    {Z₀ : ContinuumSector J G ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F} {x y : H}



variable {A : LorentzAction J G} {g : G} {f h : FourMomentum → ℂ} {a b : ℝ}

omit [CompleteSpace H] in
theorem tube_read_fixed (hf : BoundedSymbol f) (hx : J.cut d x = x) :
    J.cut d (J.read f x) = J.read f x := by
  change (J.cut d * J.read f) x = _
  rw [← (J.cut_comm hf d).eq,ContinuousLinearMap.mul_apply,hx]

omit [CompleteSpace H] in
theorem tube_band_up (hx : J.cut d x = x) (hd : d ≤ e) : J.cut e x = x := by
  calc
    _ = J.cut e (J.cut d x) := by rw [hx]
    _ = x := by rw [← ContinuousLinearMap.mul_apply,cut_right J hd,hx]

omit [CompleteSpace H] in
theorem tube_inner_star (J : JointSpectrum H) (hf : BoundedSymbol f) (x y : H) :
    ⟪x,J.read f y⟫_ℂ = ⟪J.read (fun p => star (f p)) x,y⟫_ℂ := by
  rw [J.starLaw hf.conjugate]
  simp only [star_star]

omit [CompleteSpace H] in
theorem tube_pull_bounded (A : LorentzAction J G) (g : G) (hf : BoundedSymbol f) :
    BoundedSymbol (f ∘ A.momentum g) := by
  obtain ⟨k,hk⟩ := hf.2
  exact ⟨hf.1.comp (A.motion g).continuous.measurable,k,fun p => hk _⟩

omit [CompleteSpace H] in
theorem tube_transport (hf : BoundedSymbol f) (hh : BoundedSymbol h)
    (hx : J.cut a x = x) (hy : J.cut b ((A.motion g).W x) = (A.motion g).W x)
    (eq : ∀ p ∈ tubeCone, p.1 ≤ a → (A.momentum g p).1 ≤ b → f p = h (A.momentum g p)) :
    J.read h ((A.motion g).W x) = (A.motion g).W (J.read f x) := by
  let E := energySymbol b ∘ A.momentum g
  have hE : BoundedSymbol E := tube_pull_bounded A g (energySymbol_bounded b)
  have hE' : J.read E x = x := by
    apply (A.motion g).W.injective
    rwa [JointSpectrum.cut,(A.motion g).implement _ (energySymbol_bounded _)] at hy
  have hc := tube_pull_bounded A g hh
  have ht : J.read (h ∘ A.momentum g) * J.cut a * J.read E =
      J.read f * J.cut a * J.read E := by
    unfold JointSpectrum.cut
    rw [← J.mul hc (energySymbol_bounded _),← J.mul hf (energySymbol_bounded _),
      ← J.mul (hc.product (energySymbol_bounded _)) hE,
      ← J.mul (hf.product (energySymbol_bounded _)) hE]
    apply J.congr ((hc.product (energySymbol_bounded _)).product hE)
      ((hf.product (energySymbol_bounded _)).product hE)
    intro p hp
    by_cases ha : p.1 ≤ a
    · by_cases hb : (A.momentum g p).1 ≤ b
      · simp only [Function.comp_apply,eq p hp ha hb]
      simp [E,energySymbol,hb]
    simp [energySymbol,ha]
  rw [(A.motion g).implement _ hh]
  have t := DFunLike.congr_fun ht x
  simp only [ContinuousLinearMap.mul_apply,hE',hx] at t
  rw [t]

omit [CompleteSpace H] in
theorem tube_transported_band (A : LorentzAction J G) (g : G) (hx : J.cut a x = x) :
    ∃ b, J.cut b ((A.motion g).W x) = (A.motion g).W x := by
  obtain ⟨K,hK,h⟩ := A.bounded g
  exact ⟨K*a,by simpa only [hx] using A.energy_image g (e := a) h hK x⟩

#print axioms XuGap.EnergyUnits.tube_read_fixed
#print axioms XuGap.EnergyUnits.tube_band_up
#print axioms XuGap.EnergyUnits.tube_inner_star
#print axioms XuGap.EnergyUnits.tube_pull_bounded
#print axioms XuGap.EnergyUnits.tube_transport
#print axioms XuGap.EnergyUnits.tube_transported_band

end EnergyUnits
end XuGap
