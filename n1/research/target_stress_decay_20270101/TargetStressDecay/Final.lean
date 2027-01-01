import TargetStressDecay.Critical
import TargetStressDecay.Soft

/-! Stress estimate (2) in the original representation. The forward implication uses local action and a fixed order of transfer decay. The reverse implications use the point forms alone. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
  {κ : ℝ → GoT.Test}
local notation "Op" => H →L[ℂ] H
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {η : Type*} [Fintype η] [Nonempty η]

theorem rapid_of_sources (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ι → ℝ → Op} (h : ∀ i, Recon.PointForm U κ (F i))
    {G : η → ℝ → Op} {a b u v W e : ℝ} {k N : ℕ}
    (he : 0 < e) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (w : 0 ≤ W) (growth : ∀ x, 0 < x → spectral U F x ≤ W * (1+x)^(5+k))
    (ord : 24 < N) (summ : 2*(5+k) < N)
    (res : Resolution (fun i => slice U (F i)) (height G) a b e)
    (loc : ∀ E, 0 < E → E ≤ e → ∀ L, 4 ≤ L →
      ∀ i, LocalAction (band U) (spectral U F) (G i (E/2)) u v E L N)
    (soft : Tendsto (scaled (spectral U F) 5) (𝓝[>] 0) (𝓝 0)) :
    Rapid (spectral U F) (5+k) :=
  bands (windows U) (fun i => coherent U sp g (h i)) he ha hb hu hv
    w growth soft res ord summ loc

theorem all_orders (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ι → ℝ → Op} (h : ∀ i, Recon.PointForm U κ (F i))
    {G : η → ℝ → Op} {a b u v W e : ℝ} {k N : ℕ}
    (he : 0 < e) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (w : 0 ≤ W) (growth : ∀ x, 0 < x → spectral U F x ≤ W * (1+x)^(5+k))
    (ord : 24 < N) (summ : 2*(5+k) < N)
    (res : Resolution (fun i => slice U (F i)) (height G) a b e)
    (loc : ∀ E, 0 < E → E ≤ e → ∀ L, 4 ≤ L →
      ∀ i, LocalAction (band U) (spectral U F) (G i (E/2)) u v E L N) :
    Calibrated (height F) (max a (2*b)) u v e W (5+k) ↔
      ∀ M, Short (spectral U F) (5+M) ∧ Long (height F) (5+M) := by
  rw [← soft_iff U sp g h he ha hb hu hv ord summ (by omega) w growth res loc]
  constructor
  · intro s
    have d := rapid_of_sources U sp g h he ha hb hu hv w growth ord summ res loc s
    exact fun M => ⟨small d M, heat_of_rapid U sp g h d M⟩
  intro y
  obtain ⟨A,_,b⟩ := (y 1).1
  have q : Tendsto (fun x : ℝ => A*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) (tendsto_id (α := ℝ) (x := 𝓝 0))).const_mul A
  refine squeeze_zero' ?_ ?_ q
  · filter_upwards [self_mem_nhdsWithin] with x p
    change 0 < x at p
    exact div_nonneg (height_nonneg _ _) (by positivity)
  have r : ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [r,self_mem_nhdsWithin] with x t p
  change 0 < x at p
  exact (div_le_iff₀ (by positivity : 0 < x^5)).mpr ((b x p t.le).trans_eq (by ring))

theorem original (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ι → ℝ → Op} (h : ∀ i, Recon.PointForm U κ (F i)) :
    ∃ n : ℕ, 24 ≤ n ∧
    ∀ (G : η → ℝ → Op) (a b u v e : ℝ) (N : ℕ),
      0 < e → 0 ≤ a → 0 ≤ b → 0 ≤ u → 0 ≤ v → n < N →
      Tendsto (scaled (spectral U F) 5) (𝓝[>] 0) (𝓝 0) →
      Resolution (fun i => slice U (F i)) (height G) a b e →
      (∀ E, 0 < E → E ≤ e → ∀ L, 4 ≤ L →
        ∀ i, LocalAction (band U) (spectral U F) (G i (E/2)) u v E L N) →
      ∀ M, Short (spectral U F) (5+M) ∧ Long (height F) (5+M) := by
  obtain ⟨k,W,w,t⟩ := family_growth U sp g h
  refine ⟨max 24 (2*(5+k)),le_max_left _ _,fun G a b u v e N he ha hb hu hv n s r l => ?_⟩
  have z := rapid_of_sources U sp g h he ha hb hu hv w t
    (lt_of_le_of_lt (le_max_left _ _) n) (lt_of_le_of_lt (le_max_right _ _) n) r l s
  exact fun M => ⟨small z M,heat_of_rapid U sp g h z M⟩

end
end TargetStressDecay

#print axioms TargetStressDecay.rapid_of_sources
#print axioms TargetStressDecay.all_orders
#print axioms TargetStressDecay.original
