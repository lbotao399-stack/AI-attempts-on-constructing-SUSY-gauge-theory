import MeshDelay
import MeshError

/-!
# The measured rows and a finite truncation at the same fitted band
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open Filter Topology MeasureTheory Matrix Module Submodule
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure Site Op)
open XuGap.MagneticMixedDerivatives947 (MagCoord)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m]
variable {σ : HistoryScale} {t : PrimaryHistory}
variable {S : MagneticScales} {p : PatchChoice} {W R J r e : ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {v : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {w : VacuumTime S σ.provider.ceiling σ.provider.a r W}
variable {U V : Config S.n} {b : Micro S} {d : ℝ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {a : 2 < m} {i j : FlatSite m}

structure StableMesh (v : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (a : 2 < m) (i j : FlatSite m) : Prop where
  remainder : remainderCap p.D v.terminal.B J p.s * e ≤ (m:ℝ)⁻¹^8/8
  short : ∀ L, shortList L S.x R → stencilMass L ≤ J →
    stencilPrice L*shiftPrice p.D v.terminal.B*(S.n:ℝ)⁻¹ ≤ (m:ℝ)⁻¹^8/144
  every : ∀ t : PrimaryHistory, ∀ side : t.side t.depth = S.n, ∀ h : TaylorHistory t σ,
    ∀ k : ℕ, ∀ U : Config S.n, ∀ q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4),
    let F := (v.band q k (t.connected h.estimates side)).F
    (∃ u y, PairedRead F u y) ∧
    ∀ u y, PairedRead F u y → ∀ f : ℂ, ‖f‖ ≤ (m:ℝ)⁻¹^8/4 →
      (m:ℝ)⁻¹^8/2 < (modeRead (meshBox a i) (meshBox a j) u y + f).re

def atMesh (h : TaylorHistory t σ) (side : t.side t.depth = S.n)
    (v : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (a : 2 < m) (i j : FlatSite m)
    (q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4)) (d : ℝ) : Prop :=
  ∃ k : ℕ, let F := v.band q k (t.connected h.estimates side)
    ∃ (L : List Stencil) (z : Increments S.n) (x : ℝ), normalizedTest L ∧
      shortList L S.x R ∧ stencilMass L ≤ J ∧
      NormalTerms F p.D p.s L (sampleBox S.n (meshBox a i)) (sampleBox S.n (meshBox a j)) z e ∧
      -S.C*(1+S.x)*(S.n:ℝ)^4 ≤ x ∧
      ∃ l, ∃ T : Reading F l, Nonempty (Ordered T) ∧
        ∃ u y, PairedRead F.F u y ∧ ∃ order : ℕ, d = compensated S x T (fourColumns u y) z order

variable {h : TaylorHistory t σ} {side : t.side t.depth = S.n}

theorem atMesh.lower {q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4)}
    (g : StableMesh (σ:=σ) v a i j) (tst : atMesh h side v a i j q d) : meshMargin S m ≤ d := by
  obtain ⟨k,L,z,x,norm,paths,mass,cost,price,l,T,⟨o⟩,u,y,pair,order,rfl⟩ := tst
  let rows := t.connected h.estimates side
  obtain ⟨e₀,e₁,e₂⟩ := mesh_budget (v.band q k rows)
    (chosen_projection v q k rows).1 v.length paths mass g.remainder (g.short L paths mass)
  have valid := (g.every t side h k U q).2 u y pair
  exact mesh_partial (t₀:=v.terminal) p.p.le (p.loops _ U q) q o norm cost e₀ e₁ e₂
    pair valid price order

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.atMesh.lower
