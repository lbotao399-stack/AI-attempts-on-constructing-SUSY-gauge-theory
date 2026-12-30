import StationaryTaylor

noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open MeasureTheory Filter Topology Module Submodule
open Matrix
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativePhysicalSignDefect (nativeRate)
open XuGap.ActualMagneticGraphProjector (graphC)
open XuGap.ActualStationaryHistoryProvider948 (OriginalHistory)
open XuGap.ActualStationaryCountableNative948 (NativeRows)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

/-!
## The same history supplies the two periodic matches and the fixed rate on every prefix
-/
section
open XuGap.ActualFiniteSU2OverlapU01 (Config Op SU2 Mat2 advance fundamental colorBasis)

variable {n : ℕ} [NeZero n]
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

open scoped Matrix.L2OpNorm
open XuGap.ActualU1AdjointAlgebraU01 (fund_one adjoint_one adMatrix)
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualMagneticPathTransport (displacement)
variable {g h : ℝ → SU2} {X Y : Mat2}

variable {m k : ℕ} [NeZero m] {D : Type*} [Fintype D] [DecidableEq D]
variable {U : ℝ → Config n} {B : LinkValues n}
variable {σ : HistoryScale} {d : PrimitiveStep m n} {p : FineRows m}

variable {s : StationaryTransfer d D}

structure TaylorHistory (t : PrimaryHistory) (σ : HistoryScale) where
  label : ∀ i, i < t.depth → Type
  [finite : ∀ i, ∀ v : i < t.depth, Fintype (label i v)]
  [dec : ∀ i, ∀ v : i < t.depth, DecidableEq (label i v)]
  transfer : ∀ i, ∀ v : i < t.depth, StationaryTransfer (t.data i v) (label i v)
  estimates : t.applies σ
  expansion : ∀ i, ∀ v : i < t.depth,
    OriginalTaylor (transfer i v) σ.L ((t.build σ.L).atLevel i)

attribute [instance] TaylorHistory.finite TaylorHistory.dec

variable {t : PrimaryHistory} (b : TaylorHistory t σ)

theorem TaylorHistory.equations (b : TaylorHistory t σ) : t.equations σ.L :=
  fun i v => (b.expansion i v).equations (b.estimates i v)
    ((t.build σ.L).valid (t.bound b.estimates) i v.le)

def TaylorHistory.matches (b : TaylorHistory t σ) :=
  ∀ i, ∀ v : i < t.depth, ∀ U B, LinkMotion U B →
    let w := b.transfer i v
    let p := (t.build σ.L).atLevel i
    Tendsto (fun r : ℝ => (r:ℂ)⁻¹ • w.second σ.L p (U r)) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun r : ℝ => (r:ℂ)⁻¹^2 • w.remainder σ.L p (U r)) (𝓝[≠] 0) (𝓝 0)

theorem TaylorHistory.fitted (b : TaylorHistory t σ) :
    b.matches ∧ σ.provider.terminalCost (t.build σ.L) ≤ σ.provider.ceiling ∧
      t.side 0 = σ.L^t.depth * t.side t.depth := by
  have u := t.bound b.estimates
  refine ⟨?_,σ.provider.terminal_le _ u,t.travel b.estimates⟩
  intro i v U B h
  have g := (t.build σ.L).valid u i v.le
  exact ⟨(b.expansion i v).first_fit (b.estimates i v) g h,
    (b.expansion i v).second_fit (b.estimates i v) g h⟩
end

/-!
## One unbounded terminal side for the same restored curve and the signed four-mode measurements
-/
section
open XuGap.ActualFiniteSU2OverlapU01 (Site Config Op)

variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {p : PatchChoice} {W C ε : ℝ} {j K : ℕ} {x y : CellSpace}
variable {G H : Matrix (FullIndex n) (FullIndex n) ℂ} {F : Op n}

open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
open XuGap.MagneticFock947
open scoped ContDiff
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {S : MagneticScales} {σ : HistoryScale} {t : PrimaryHistory}

def PrimaryHistory.terminal (t : PrimaryHistory) (σ : HistoryScale) (b : t.side t.depth = n)
    (A : Config n) :=
  spinAverage (((t.build σ.L).rowsAt b).raw A)

theorem fitted_terminal (h : FixedLines p.s x y) (σ : HistoryScale)
    (f g : C(UnitBox,ℝ)) (e : 0 < ε) :
    ∃ L : ℕ, ∀ i l : ℕ, L ≤ l → ∀ n : ℕ, ∀ [NeZero n], n = 32*3^i*3^l →
    ∀ A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4), ∀ j : ℕ,
    ∀ t : PrimaryHistory, ∀ a : t.side t.depth = n, ∀ b : TaylorHistory t σ,
    let G := t.terminal σ a A
    let F := terminalGraph j A G
    b.matches ∧ σ.provider.terminalCost (t.build σ.L) ≤ σ.provider.ceiling ∧
    Witness p.s p.c j (3^p.j) A G F ∧
    ‖modeProjection F-limitingProjection p.s‖ ≤
      readRate p.s (totalPrice p.D (historyPrice p.s σ.provider))*(n:ℝ)⁻¹ ∧
    ∀ u z, PairedRead F u z → ‖modeRead f g u z-continuumPair f g x y‖ < ε := by
  obtain ⟨L,d⟩ := blocking_terminal (p:=p) h σ f g e
  refine ⟨L,?_⟩
  intro i l m n _ side A q j t a b
  exact ⟨b.fitted.1,b.fitted.2.1,d i l m n side A q j _ (t.bound b.estimates)
    a _ (Or.inl rfl)⟩
end

/-!
## Simultaneous signed reading with a fixed separated physical pair on every admissible history
-/
section
open XuGap.ActualFiniteSU2OverlapU01 (Site Config Op)

variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {p : PatchChoice} {W C ε : ℝ} {j K : ℕ} {x y : CellSpace}
variable {G H : Matrix (FullIndex n) (FullIndex n) ℂ} {F : Op n}

open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
open XuGap.MagneticFock947
open scoped ContDiff
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {S : MagneticScales} {σ : HistoryScale} {t : PrimaryHistory}

theorem fitted_patch (p : PatchChoice) (N : ℕ) :
    ∃ m : ℕ, ∃ _inst : NeZero m, ∃ z₀ : 2 < m, N ≤ m ∧
    ∃ (i j : FlatSite m) (x y : CellSpace), FixedLines p.s x y ∧
      commonBox (meshCell m (meshPoint i)) (meshCell m (meshPoint j)) ∧
      tsupport (meshCell m (meshPoint i)) ×ˢ tsupport (meshCell m (meshPoint j)) ⊆ offPeriods ∧
      (m:ℝ)⁻¹^8 < (continuumPair (meshBox z₀ i) (meshBox z₀ j) x y).re ∧
      ∀ σ : HistoryScale, ∀ B R : ℝ, 0 < R →
      ∀ᶠ z : ℝ in atTop, ∀ l : ℕ, ((32*3^l:ℕ):ℝ) ≤ B*blockRadius z →
      ∀ S : MagneticScales, S.x = z → S.n = 32*3^l*3^(periodIndex z l) → S.c ≤ p.c →
        ∃ d : Admitted p S σ.provider.ceiling σ.provider.a R, 0 < S.volume ∧
          S.volume ≤ (linkMeasure S.n).real (patch (center d.terminal) ((S.n:ℝ)⁻¹^4)) ∧
          ∀ A ∈ patch (center d.terminal) ((S.n:ℝ)⁻¹^4), good d.terminal A ∧
          ∀ k : ℕ, ∀ t : PrimaryHistory, ∀ a : t.side t.depth = S.n,
          ∀ b : TaylorHistory t σ,
          let G := t.terminal σ a A
          let F := terminalGraph k A G
          b.matches ∧ σ.provider.terminalCost (t.build σ.L) ≤ σ.provider.ceiling ∧
          Witness p.s S.c k (3^p.j) A G F ∧
          (∃ u v, PairedRead F u v) ∧
          ∀ u v, PairedRead F u v → ∀ e : ℂ, ‖e‖ ≤ (m:ℝ)⁻¹^8/4 →
            (m:ℝ)⁻¹^8/2 < (modeRead (meshBox z₀ i) (meshBox z₀ j) u v + e).re := by
  obtain ⟨m,v,t,z,i,j,x,y,l,r,e,u,h⟩ := blocking_chart p N
  refine ⟨m,v,t,z,i,j,x,y,l,r,e,u,?_⟩
  intro σ B R pos
  filter_upwards [h σ B R pos] with w d
  intro k y S s c b
  obtain ⟨d,a,g,f⟩ := d k y S s c b
  refine ⟨d,a,g,?_⟩
  intro A q
  refine ⟨(f A q).1,?_⟩
  intro k t z p
  exact ⟨p.fitted.1,p.fitted.2.1,(f A q).2 k _ (t.bound p.estimates)
    z _ (Or.inl rfl)⟩
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.TaylorHistory.equations
#print axioms XuGap.MagneticGrid.TaylorHistory.fitted
#print axioms XuGap.MagneticGrid.fitted_terminal
#print axioms XuGap.MagneticGrid.fitted_patch
