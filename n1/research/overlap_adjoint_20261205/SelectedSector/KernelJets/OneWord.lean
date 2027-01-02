import KernelJets.MovingIntegral
import KernelJets.Local
import InteriorJets.OneWord

/-! One ordered term in the moving law. The extra derivative rate enters additively before the power, while the support loss is paid by the same whole-word weight. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open GroupedPaths Guarded MeasureTheory Matrix InteriorJets WickJets
open scoped ENNReal
variable {Out J Seed γ ι χ : Type} [Fintype Out] [DecidableEq J] [Fintype γ]
    [Fintype ι] [DecidableEq ι] [Fintype χ] {chart : Set (ι → ℝ)}
    {β : ℂ} {Kc Dc ac R : ℝ} (coord : J × χ ↪ ι) (pre : Finset J)
    {Q C0 : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ρ : γ → (ι → ℝ) → ℂ}
    (data : GaussianData Q C0 β Kc Dc ac R 1 0 (embed coord pre) d x ρ (fun _ => 1) chart)
    (dom : MeasurableSet chart)
open SignedRows RetainedPaths ConnectedGas PhysicalKeys
open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {α s q W Bp δ h η : ℝ} {N l m b r M : ℕ} [NeZero m] [NeZero l]
    {I : Type} [LinearOrder Out] {n : I → ℕ}
    (Ao : Paths chart α (Fin N) Out) (Cp : Paths chart α (Fin N) (Fin N)) (cut : ℕ)
    (key : ∀ i, Fin (n i) ↪ Fin N) (a : chart → I → ℂ)
    (origin : Index) (root : I → Site (l*m)) (old : I → Finset (Site (l*m)))
    {U : chart → ActualFiniteSU2OverlapU01.Config (l*m)}
    {X : Fin N → ActualFiniteSU2OverlapU01.Site (l*m)}
    {Z : Out → ActualFiniteSU2OverlapU01.Site (l*m)}
    {D : letter Ao Cp cut → chains (l*m)}

variable [Fintype J] (links : J ↪ ActualFiniteSU2OverlapU01.Link (l*m))
    (blocked : Seed → Finset (Site m)) (assignment : assigned Ao Cp cut U X Z r D)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pos : 0 < b) (fine : r ≤ 2*b)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (X (key i j)) ∈ old i)
    {μ d₁ D₁ H₁ C₁ : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K₁ e p : ℕ} {u : E}
    {b₀ D₂ : ℝ} {F₀ : chart → E → ℂ}
    (hb₀ : 0 ≤ b₀)
    (varied : Variation K₁ u D₂ (fun z => b₀ * ∏ i, ratioPrice d x i z.val) F₀)
    (pr : 0 < R) (lo : 1 < d₁) (hi : d₁ < 2)
    (hd : 0 ≤ D₁) (hh : 1 ≤ H₁) (loss : controls χ K₁ d₁ H₁) (hc : 0 ≤ C₁)
    (hm : e ≤ K₁) (v : Fin e → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    (delay : 2*ac*Kc*Fintype.card χ +
      4*(μ + Real.log ((2*(b:ℝ)+1)^4 * ((l^4*4:ℕ) : ℝ))) ≤ ac*R^2)

include data dom assignment hw pos fine base occ hb₀ varied pr lo hi hd hh loss hc hm hv delay in
theorem tilted_word (hs : 0 ≤ s) (hbare : 0 ≤ h) (j i : ℕ) (z : Site m)
    (t₀ : orders (PhysicalKeys.roster Ao Cp cut key s q h)) (ext :
    let size := ∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ)
    Extension K₁ u R (D₁*(size+1)^p) (C₁*(size+1)^(p+1))
      (fee Ao Cp cut key w D t₀) (fun y z => ordered Ao Cp cut key a t₀.2 z y)) :
    let region := enlarged Ao Cp cut key old origin (M+600) b r X D
    let record := queries Ao Cp cut key (s := s) (q := q) (h := h) old origin M b r links X D
    let Fv := fun p y => reading Q β (branch coord blocked (record ∘ t₀.2) ext F₀ d₁ p y) u v
    let W₀ := testWeight Ao Cp cut key old origin (M+600) j b r z δ i X D t₀
    ENNReal.ofReal W₀ * (∑ p, ENNReal.ofReal
        (Real.exp (μ*((fresh (record ∘ t₀.2) pre p).card:ℝ))) *
      ∑ y, ∫⁻ z, ENNReal.ofReal ‖Fv p y z‖) ≤
      ENNReal.ofReal ((4*(H₁*D₁)*multiplier l M b+(D₂+C₁))^e *
        wholePrice region z b (net Ao Cp cut key D w)
          (ConnectedGas.size Ao Cp cut key old r D) (j+(p+1)*e) (δ+1) i t₀) *
      integralPrice β Kc Dc ac R 1 e (embed coord pre) x (b₀) := by
  intro region record Fv W₀
  let size := ∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ)
  have hf := fee_nn Ao Cp cut key w hw hs hbare D t₀
  have hs₀ : 0 ≤ size := by unfold size; positivity
  have hH := zero_le_one.trans hh
  have h₁ : 0 ≤ D₁*(size+1)^p := by positivity
  have h₂ : 0 ≤ C₁*(size+1)^(p+1) := by positivity
  have hw₀ : 0 ≤ W₀ := testWeight_nn Ao Cp cut key old origin _ j b z i X D t₀
  have hd₂ := varied.rate
  have prod : 0 ≤ (4*(H₁*(D₁*(size+1)^p)) *
      (∑ n, (((record ∘ t₀.2) n).guards.length:ℝ)) + (D₂+C₁)*(size+1)^(p+1))^e *
      fee Ao Cp cut key w D t₀ := by positivity
  have up := varied.increase (le_mul_of_one_le_right hd₂
    (one_le_pow₀ (n := p+1) (le_add_of_nonneg_left hs₀ : 1 ≤ size+1)))
  have total := moving_bound coord blocked (record ∘ t₀.2) pr lo hi h₁ hh loss h₂ hf ext
    up pre data dom hb₀ (fun _ => le_rfl) hm v hv μ
  have price_id (a b : ℝ) :
      (a+(D₂*(size+1)^(p+1)+C₁*(size+1)^(p+1)))^e * (b₀*b) =
      b₀*((a+(D₂+C₁)*(size+1)^(p+1))^e*b) := by rw [add_mul]; ring
  rw [price_id] at total
  have bound : factor (Fintype.card χ) Kc ac R μ * (2*(b:ℝ)+1)^4 *
      Fintype.card (Site l × Fin 4) ≤ 1 := by
    rw [directions,threshold]
    exact Or.inr delay
  have step := one_unit b region t₀.2 record (links.trans (location l m origin))
    (fun _ => Finset.Subset.refl _) (fun _ => within origin links M b _) pre
    (show 0 ≤ factor (Fintype.card χ) Kc ac R μ from (Real.exp_pos _).le) bound
  refine (mul_le_mul_right total _).trans ?_
  rw [one_factor coord pre β Kc Dc ac R 1 e x _ prod,← mul_assoc,← mul_assoc,
    ← ENNReal.ofReal_mul hw₀,← ENNReal.ofReal_mul (mul_nonneg hw₀ (Real.exp_pos _).le)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left step hw₀) prod).trans
    (fee_moment Ao Cp cut key (δ := δ) root old assignment origin M j b z pos fine base occ
      links w hw hs hbare (add_nonneg hd₂ hc) hd hH p e i t₀)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.tilted_word
