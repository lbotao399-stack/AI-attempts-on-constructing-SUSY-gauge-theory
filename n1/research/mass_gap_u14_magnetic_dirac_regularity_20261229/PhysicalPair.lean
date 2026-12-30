import Regularity.ChartData
import Regularity.CenterScale
import Regularity.MonotonePair
import Regularity.Width

/-!
# Transferring the moving cap price to the original physical pair
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {s : Selection} {x y : CellSpace}

open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticFock947
variable {n K : ℕ} [NeZero n] {B R δ c D : ℝ} {a b : Vec} {h k : C(UnitBox,ℝ)}

variable {p : PatchChoice} {A : Config n} {β : ℝ}

variable {S : MagneticScales} {M : ℕ} {ρ Q : ℝ} {u : Micro S} {f g : Vec → ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (r : Micro S) : NeZero r.side := ⟨(micro_side r).ne'⟩

variable {N : ℕ} {P : ℝ}

variable {t d : ℝ} {φ ψ : Vec → ℝ}

def inserted (u : Micro S) (f g : Vec → ℝ) (P : ℝ) :=
  let F := periodize S.period f
  let G := periodize S.period g
  testAt u.side F = f ∘ centeredSite u ∧ testAt u.side G = g ∘ centeredSite u ∧
  certified u F G P ∧ normalizedMass u F G = rawRead u (rawMass u F) (rawMass u G)

theorem physical_insert (h : Physical f g) (t₀ : Charts S.period f g)
    {s : ℝ} (pf : patchValue f a s ρ) (pg : patchValue g b t ρ) (w : 4*ρ < S.period)
    (e : Even u.side)
    (r : certified u (cap (embedPoint S.period a) (ρ/S.period))
      (cap (embedPoint S.period b) (ρ/S.period)) P) :
    inserted u f g (s*t*P) := by
  have a₀ := t₀.fit₁ a (subset_tsupport _ (pf.1.trans_le
    (pf.2.2 _ (by rw [dist_self];exact pf.2.1.le))).ne')
  have b₀ := t₀.fit₂ b (subset_tsupport _ (pg.1.trans_le
    (pg.2.2 _ (by rw [dist_self];exact pg.2.1.le))).ne')
  refine ⟨physical_sampling t₀.fit₁ u,physical_sampling t₀.fit₂ u,?_,normalized_mass u e _ _⟩
  refine certified_mono e pf.1 pg.1 (cap_smooth _ _).continuous (cap_smooth _ _).continuous
    t₀.left.continuous t₀.right.continuous
    (fun _ _ => (cap_bounds _ _ _).1) (fun _ _ => (cap_bounds _ _ _).1) ?_ ?_ r
  · intro y v
    rw [same_on_box t₀.pos t₀.fit₁ v]
    exact physical_cap pf h.fpos a₀ w y v
  · intro y v
    rw [same_on_box t₀.pos t₀.fit₂ v]
    exact physical_cap pg h.gpos b₀ w y v

def localCertificate (p : PatchChoice) (f g : Vec → ℝ) (L c ρ P : ℝ)
    (N M₀ : ℕ) (u : Micro S) :=
  let δ := ρ/S.period
  let M := inverseRadius P δ M₀ N
  M₀ ≤ M ∧ P < (M:ℝ)*δ^N ∧ (M:ℝ)*δ^N ≤ P+M₀+2 ∧
  inserted u f g (L * price u p M (c*δ^N))

#print axioms XuGap.MagneticGrid.Regularity.inserted
#print axioms XuGap.MagneticGrid.Regularity.physical_insert
#print axioms XuGap.MagneticGrid.Regularity.localCertificate

end XuGap.MagneticGrid.Regularity
