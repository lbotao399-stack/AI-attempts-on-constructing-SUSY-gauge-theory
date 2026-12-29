import ResidueEstimate

/-!
# The actual collected band recovers the weak magnetic residue uniformly over all depths
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open Filter Topology Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m] {a M : ℝ}
variable {Λ : Type} {i j : FullIndex n} {A : Config n}

variable {σ : HistoryScale} {t : PrimaryHistory}

open XuGap.MagneticFock947
open Module Submodule
variable {S : MagneticScales} {p : PatchChoice} {W R J r e : ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {v : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {w : VacuumTime S σ.provider.ceiling σ.provider.a r W}
variable {U V : Config S.n}

open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {b : Micro S} {d : ℝ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩

local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

open XuGap.NativePTransitions947 (Vec)
open XuGap.ActualFiniteSU2OverlapU01 (Op)
open scoped ContDiff
variable {s : Selection} {X Y : CellSpace} {F : Op n} {ζ : ℂ}

theorem uniform_residue (p : PatchChoice) (σ : HistoryScale) :
    ∃ L : ℕ, ∀ i l : ℕ, L ≤ l → ∀ S : MagneticScales, S.n = 32*3^i*3^l →
      ∀ (r J R e : ℝ) (v : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
        (U : Config S.n) (q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4))
        (k : ℕ) (t : PrimaryHistory) (b : t.side t.depth = S.n) (h : TaylorHistory t σ),
      let F := (v.band q k (t.connected h.estimates b)).F
      let c := readRate p.s (totalPrice p.D (historyPrice p.s σ.provider))*(S.n:ℝ)⁻¹
      ‖modeProjection F-limitingProjection p.s‖ ≤ c ∧
      ∀ ζ : ℂ, 0 < ‖ζ‖ → ‖ζ‖ < p.s.ε/96 → ∀ Y : CellSpace,
        ∃! X, weakGraph p.s X (Y+ζ • X) ∧
          ‖modeProjection F Y + ζ • X‖ ≤ (c + ‖ζ‖*(p.s.ε/96-‖ζ‖)⁻¹)*‖Y‖ := by
  obtain ⟨x,y,l⟩ := lines_exist p.s
  obtain ⟨L,a⟩ := fitted_terminal (p:=p) l σ 0 0 zero_lt_one
  refine ⟨L,?_⟩
  intro i j u S side r J R e v U q k t b h
  have w := (a i j u S.n side U q k t b h).2.2.2.1
  have eq := (h.marked_band b v q k).2.2.2.1
  dsimp only
  rw [eq]
  refine ⟨w,?_⟩
  intro ζ z m Y
  obtain ⟨X,d,f⟩ := (magnetic_disk p.s).2 ζ z m Y |>.1
  exact ⟨X,⟨d,finite_residue w m d⟩,fun _ t => f _ t.1⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.uniform_residue
