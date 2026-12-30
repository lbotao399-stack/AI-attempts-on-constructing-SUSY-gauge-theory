import Recovered.Diagonal

/-! Only successful stages pay for local Ward errors. The same choices preserve other ordered limits. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}
variable {g : Law p.s S d} {k : ℕ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {L : Micro S} {δ η : ℝ}
variable {Y : Readings t z g k} {T : Chain L.side S.n}
variable {ρ σ θ : ℝ}
variable {x₀ : Sight p} {ε : ℝ} {f₁ f₂ : C(UnitBox,ℝ)}
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W} {b₀ : Terms s.scale}
variable {F : Boxes S} {I : ℕ → ℕ} {z₀ : SectorLimits F I}
variable {R : ℕ → ℝ} {P : ∀ k, 0 < R k} {Z : ShellSelection P z₀}
variable {h₀ : C(PairBox,ℝ)}

variable (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    {v u : Terms s.scale} (z₁ : ShellSelection P z₀)
variable {G₁ : ℕ → ℕ → Prop}


def allowed (z : SectorLimits F I) (G : ℕ → ℕ → Prop) :=
  ∀ᶠ t in inOrder, G (z.ψ t.1) (z.φ t.2)

def chosenStages (G : ℕ → ℕ → Prop) :=
  inOrder ⊓ Filter.principal {t | G t.1 t.2}

def smallDefect (F : Boxes S) (I : ℕ → ℕ) (G : ℕ → ℕ → Prop) :=
  ∀ x ∈ offPeriods, ∃ U ∈ 𝓝 x, ∀ᶠ m in atTop, ∀ y ∈ U, clearPath m x y →
    Tendsto (fun t => defect (F.fixed (I t.1) t.2) m x y) (chosenStages G) (𝓝 0)

theorem refined_stages (g₀ : allowed z₀ G₁) : Tendsto (refineIndex z₀) inOrder (chosenStages G₁) :=
  tendsto_inf.mpr ⟨refinement z₀,tendsto_principal.mpr g₀⟩

theorem inherit_motion (g₀ : allowed z₀ G₁) (c : smallDefect F I G₁) : directed z₀ inOrder := by
  intro x e
  obtain ⟨U,h,j⟩ := c x e
  refine ⟨U,h,?_⟩
  filter_upwards [j] with m q
  intro y b a
  have i := (q y b a).comp (refined_stages g₀)
  simp only [Function.comp_def,refineIndex] at i
  unfold SectorLimits.stage
  exact i

theorem select_paid (F : Boxes S) (I : ℕ → ℕ)
    (h : ∀ n : ℕ, ∃ᶠ j in atTop, ∀ i ≤ n, G₁ i j) :
    ∃ z : SectorLimits F I, Nonempty (ShellSelection (R:=fun _ => 1)
      (fun _ => zero_lt_one) z) ∧ allowed z G₁ := by
  obtain ⟨q,r,e⟩ := diagonal h
  obtain ⟨z,b,c⟩ := select_thin F I q r (R:=fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨z,b,Filter.eventually_curry_iff.mpr (Eventually.of_forall fun i => ?_)⟩
  filter_upwards [z.fine.tendsto_atTop.eventually (eventually_ge_atTop (q (z.ψ i)))] with j u
  obtain ⟨k,hk⟩ := c (Set.mem_range_self j)
  rw [←hk]
  exact e _ _ (r.le_iff_le.mp (u.trans_eq hk.symm))

#print axioms XuGap.MagneticGrid.Recovered.allowed
#print axioms XuGap.MagneticGrid.Recovered.chosenStages
#print axioms XuGap.MagneticGrid.Recovered.smallDefect
#print axioms XuGap.MagneticGrid.Recovered.refined_stages
#print axioms XuGap.MagneticGrid.Recovered.inherit_motion
#print axioms XuGap.MagneticGrid.Recovered.select_paid

end XuGap.MagneticGrid.Recovered
end
