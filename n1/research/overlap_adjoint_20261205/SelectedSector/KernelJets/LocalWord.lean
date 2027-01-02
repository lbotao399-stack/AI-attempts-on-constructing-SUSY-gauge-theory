import KernelJets.LocalExchange
import InteriorJets.LocalPrice

/-! One summable whole-word price dominates every contracted order in the neighbourhood. This uses the top size moment only once. -/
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

omit [DecidableEq J] in
include data dom assignment hw pos fine base occ varied pr lo hi hd hh loss hc hm hv in
theorem local_word (hs : 0 ≤ s) (hbare : 0 ≤ h)
    (t₀ : orders (PhysicalKeys.roster Ao Cp cut key s q h)) (ext :
    let size := ∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ)
    Extension K₁ u R (D₁*(size+1)^p) (C₁*(size+1)^(p+1))
      (fee Ao Cp cut key w D t₀) (fun y z => ordered Ao Cp cut key a t₀.2 z y))
    {center : E} (bounds : ext.valid center) {A₂ L₂ : ℝ}
    (ha₂ : 0 ≤ A₂) (hl₂ : 0 ≤ L₂)
    (near : ∀ v, priced K₁ center (A₂*energy v.val)
      (L₂ * (∏ i, ratioPrice d x i v.val) * Real.exp (1/(16*Kc)*energy v.val)) (F₀ v))
    (L : Finset (picks (queries Ao Cp cut key old origin M b r links X D ∘ t₀.2)))
    (y : Finset Out) (j i : ℕ) (z : Site m)
    (coef : ℂ) (mask : ‖coef‖ ≤ testWeight Ao Cp cut key old origin (M+600) j b r z δ i X D t₀) :
    let record := queries Ao Cp cut key (s := s) (q := q) (h := h) old origin M b r links X D
    ‖(coef * ∑ p ∈ L, ∫ z, reading Q β (branch coord blocked (record ∘ t₀.2) ext F₀ d₁ p y) center v z)‖ ≤
      ((∫ z, major Q β Kc d x K₁ z)*L₂) *
        ((4*(H₁*D₁)*multiplier l M b+(A₂+C₁+1))^K₁ *
        wholePrice (enlarged Ao Cp cut key old origin (M+600) b r X D) z b
          (net Ao Cp cut key D w) (ConnectedGas.size Ao Cp cut key old r D)
          (j+(p+1)*K₁) (δ+1) i t₀) := by
  intro record
  let size := ∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ)
  have hf := fee_nn Ao Cp cut key w hw hs hbare D t₀
  have hs₀ : 0 ≤ size := by unfold size; positivity
  have hH := zero_le_one.trans hh
  have h₁ : 0 ≤ D₁*(size+1)^p := by positivity
  have h₂ : 0 ≤ C₁*(size+1)^(p+1) := by positivity
  have grow (z : chart) := (near z).enlarge (mul_nonneg ha₂ (energy_pos _).le)
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha₂
      (one_le_pow₀ (n := p+1) (le_add_of_nonneg_left hs₀ : 1 ≤ size+1))) (energy_pos _).le)
    ((norm_nonneg _).trans (near z).value) le_rfl
  have price := partial_price coord blocked (record ∘ t₀.2) pr lo hi h₁ hh loss h₂ hf ext
    varied pre data dom hm v hv (by positivity) hl₂ bounds grow L y
  rw [← add_mul A₂ C₁] at price
  have hw₀ := (norm_nonneg _).trans mask
  have main := fee_moment Ao Cp cut key (δ := δ) root old assignment origin M j b z pos fine base occ
    links w hw hs hbare (add_nonneg (add_nonneg ha₂ hc) zero_le_one) hd hH p K₁ i t₀
  rw [norm_mul]
  refine (mul_le_mul mask price (norm_nonneg _) hw₀).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (inflate hw₀ (by positivity) (add_nonneg ha₂ hc) hs₀ (Nat.cast_nonneg _) hf hm main)
    (mul_nonneg (integral_nonneg (major_nn data K₁)) hl₂)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.local_word
