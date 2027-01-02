import KernelJets.LocalWord
import InteriorJets.Series

/-! Signed series differentiation at a common held input. The common law varies with the argument and all selections may be masked independently of that argument. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open GroupedPaths Guarded MeasureTheory Matrix InteriorJets WickJets
open Filter Topology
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
    (hm : e < K₁) (v : Fin (e+1) → E) (hv : ∀ i, ‖v i‖ ≤ 1)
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
    (j : ℕ) (small : (2*(b:ℝ)+1)^4 * hitCost l b (M+600) (j+(p+1)*K₁) ((δ+1)+1) η ≤ 1)
    (ext : ∀ t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h),
    let size := ∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ)
    Extension K₁ u R (D₁*(size+1)^p) (C₁*(size+1)^(p+1))
      (fee Ao Cp cut key w D t₀) (fun y z => ordered Ao Cp cut key a t₀.2 z y))

omit [DecidableEq J] in
include data dom assignment hb₀ varied hw pos fine base occ pr lo hi hd hh loss hc hm hv
  ha pp pw cap hs hb cl op pc fits hη pay small in
theorem moving_series
    (common : ∀ᶠ w in 𝓝 u, ∀ t₀, (ext t₀).valid w)
    (L : ∀ t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h),
      Finset (picks (queries Ao Cp cut key old origin M b r links X D ∘ t₀.2)))
    (y : Finset Out) (i : ℕ) (z : Site m)
    (coef : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h) → ℂ)
    (mask : ∀ t₀, ‖coef t₀‖ ≤
      testWeight Ao Cp cut key old origin (M+600) j b r z δ i X D t₀) :
    let record := queries Ao Cp cut key (s := s/W^3) (q := q) (h := h) old origin M b r links X D
    let Fv := fun (m₀ : ℕ) (dirs : Fin m₀ → E) (t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h)) (center : E) =>
      coef t₀ * ∑ p ∈ L t₀, ∫ z, reading Q β (branch coord blocked (record ∘ t₀.2) (ext t₀) F₀ d₁ p y) center dirs z
    Summable (fun t₀ => Fv e (Fin.tail v) t₀ u) ∧
    Summable (fun t₀ => Fv (e+1) v t₀ u) ∧
    HasDerivAt (fun c : ℝ => ∑' t₀, Fv e (Fin.tail v) t₀ (u + c • v 0))
      (∑' t₀, Fv (e+1) v t₀ u) 0 := by
  intro record Fv
  have sum := decorated_tail Ao Cp cut key root old assignment origin (M+600) (j+(p+1)*K₁) b z
    (add_nonneg pp zero_le_one) fits pos fine hη base occ ha pw cap hs hb cl op pc w hw pay small i
  have hs' := div_nonneg hs (pow_nonneg pw.le 3)
  have hbare := ((pow_pos pw 3).trans_le cap).le
  have kp := data.pos
  obtain ⟨A₂,l₂,ha₂,h₂,near⟩ := varied.near (1/(16*Kc)) (by positivity)
  let L₂ := l₂*b₀
  have hl₂ : 0 ≤ L₂ := mul_nonneg h₂ hb₀
  have all : ∀ᶠ center in 𝓝 u, ∀ v, priced K₁ center (A₂*energy v.val)
      (L₂ * (∏ i, ratioPrice d x i v.val) * Real.exp (1/(16*Kc)*energy v.val)) (F₀ v) := by
    filter_upwards [near] with center h v
    unfold L₂
    rw [mul_assoc l₂ b₀]
    exact h v
  refine line_series u (v 0) (Fv e (Fin.tail v)) (Fv (e+1) v)
    ((sum.1.mul_left ((4*(H₁*D₁)*multiplier l M b+(A₂+C₁+1))^K₁)).mul_left ((∫ z, major Q β Kc d x K₁ z)*L₂)) ?_
  filter_upwards [common.eventually_nhds,all.eventually_nhds] with center ok price
  intro t₀
  have bounds : ∀ᶠ a in 𝓝 center, (ext t₀).valid a := ok.mono fun _ h => h t₀
  have unit : ∀ j, ‖Fin.tail v j‖ ≤ 1 := fun j => hv j.succ
  have both (m₀ : ℕ) (h₀ : m₀ ≤ K₁) (dirs : Fin m₀ → E) (h₁ : ∀ i, ‖dirs i‖ ≤ 1) :=
    local_word coord pre data dom Ao Cp cut key a origin root old links blocked assignment
      w hw pos fine base occ varied pr lo hi hd hh loss hc h₀ dirs h₁ hs' hbare t₀
      (ext t₀) bounds.self_of_nhds ha₂ hl₂ price.self_of_nhds (L t₀) y j i z (coef t₀) (mask t₀)
  refine ⟨?_,both e hm.le _ unit,both (e+1) hm _ hv⟩
  let size := ∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ)
  have hf := fee_nn Ao Cp cut key w hw hs' hbare D t₀
  have hs₀ : 0 ≤ size := by unfold size; positivity
  have h₁ : 0 ≤ D₁*(size+1)^p := by positivity
  have h₂ : 0 ≤ C₁*(size+1)^(p+1) := by positivity
  refine HasDerivAt.const_mul (coef t₀) (HasDerivAt.fun_sum fun p _ => ?_)
  exact local_exchange coord blocked (record ∘ t₀.2) pr lo hi h₁ hh loss h₂ hf (ext t₀)
    varied pre data dom ha₂ hl₂ (bounds.and price) p y hm v hv

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.moving_series
