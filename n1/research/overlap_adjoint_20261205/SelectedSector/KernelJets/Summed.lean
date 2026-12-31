import KernelJets.OneWord
import InteriorJets.Summed

/-! All selected words on the common chart with the moving factors. The tail event, occurrence count and position moment are combined at the same derivative order. -/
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

variable (ha : 0 ≤ α) (pp : 0 ≤ δ) (pw : 0 < W) (cap : W^3 ≤ h) (hs : 0 ≤ s)
    (hb : 0 ≤ Bp) (cl : W^2 * Real.exp (-((cut+1:ℕ):ℝ)/2) ≤ 1)
    (op : Ao.cap (s/W^3)) (pc : Cp.cap (Bp*W^2))
    (fits : 2*((δ+1)+1)*(tileCount (M+600):ℝ) ≤ l)
    (hη : 0 ≤ η)
    (pay : ∀ u (v : Finset I), (∀ i ∈ v, root i = u) →
      ∑ i ∈ v, Real.exp (coverNumber r (old i)) * w i *
        (widthCost s q 1 Bp/W^3)^n i ≤ η)
    (j : ℕ) (small : (2*(b:ℝ)+1)^4 * hitCost l b (M+600) (j+(p+1)*e) ((δ+1)+1) η ≤ 1)
    (ext : ∀ t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h),
    let size := ∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ)
    Extension K₁ u R (D₁*(size+1)^p) (C₁*(size+1)^(p+1))
      (fee Ao Cp cut key w D t₀) (fun y z => ordered Ao Cp cut key a t₀.2 z y))

include data dom assignment hw pos fine base occ hb₀ varied pr lo hi hd hh loss hc hm hv delay
  ha pp pw cap hs hb cl op pc fits hη pay small in
theorem moving_sum (i : ℕ) (z : Site m) :
    let record := queries Ao Cp cut key (s := s/W^3) (q := q) (h := h) old origin M b r links X D
    let Fv := fun (t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h)) p y =>
      reading Q β (branch coord blocked (record ∘ t₀.2) (ext t₀) F₀ d₁ p y) u v
    let hit := hitCost l b (M+600) (j+(p+1)*e) ((δ+1)+1) η
    (∑' t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h),
      ENNReal.ofReal (testWeight Ao Cp cut key old origin (M+600) j b r z δ i X D t₀) *
        (∑ p, ENNReal.ofReal (Real.exp (μ*((fresh (record ∘ t₀.2) pre p).card:ℝ))) *
          ∑ y, ∫⁻ z, ENNReal.ofReal ‖Fv t₀ p y z‖)) ≤
      integralPrice β Kc Dc ac R 1 e (embed coord pre) x
        (b₀ * ((4*(H₁*D₁)*multiplier l M b+(D₂+C₁))^e * (hit * ((2*(b:ℝ)+1)^4 * hit)^i))) := by
  intro record Fv hit
  have sum := decorated_tail Ao Cp cut key root old assignment origin (M+600) (j+(p+1)*e) b z
    (add_nonneg pp zero_le_one) fits pos fine hη base occ ha pw cap hs hb cl op pc w hw pay small i
  have hs' := div_nonneg hs (pow_nonneg pw.le 3)
  have hbare := ((pow_pos pw 3).trans_le cap).le
  have hp := net_nonneg Ao Cp cut key D w hw hs' hbare (q := q)
  have hH := zero_le_one.trans hh
  have hd₂ := varied.rate
  have hn : 0 ≤ (4*(H₁*D₁)*multiplier l M b+(D₂+C₁))^e := by positivity
  refine sum_price coord pre β Kc Dc ac R 1 e x (b₀) _ _ ?_ ?_
    ⟨sum.1.mul_left ((4*(H₁*D₁)*multiplier l M b+(D₂+C₁))^e),?_⟩
  · exact fun t₀ => mul_nonneg hn (whole_nn _ _ _ _ hp _ _ _ _ t₀)
  · exact fun t₀ => tilted_word coord pre data dom Ao Cp cut key a origin root old
      links blocked assignment w hw pos fine base occ hb₀ varied pr lo hi hd hh loss hc hm v hv delay
      hs' hbare j i z t₀ (ext t₀)
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left sum.2 hn

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.moving_sum
