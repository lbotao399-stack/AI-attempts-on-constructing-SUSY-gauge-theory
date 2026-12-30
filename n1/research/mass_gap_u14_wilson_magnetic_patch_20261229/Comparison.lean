import WilsonPatch.Normalizer
import WilsonPatch.Regime

/-!
# One comparison for all profiles on the entire charged patch
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)

variable {n : ℕ} [NeZero n] {A U : Config n} {r : Reference}
    {G T : Matrix (FullIndex n) (FullIndex n) ℂ} {W : ℝ}

def price (r : Reference) := fineCost*r.p.D
def variation (r : Reference) (n : ℕ) :=
  24*(14*(spread r.p.s (price r) (price r)/n))

theorem stationary_match (r : Reference) (k : ℕ)
    (a : A ∈ pool r n) (b : U ∈ pool r n)
    (g : r.p.late W 0 n) (z : Stationary G W) (t : Stationary T W)
    (s : 7*(spread r.p.s (totalPrice r.p.D W) (totalPrice r.p.D W)/n) < 1) :
    Match (14*(spread r.p.s (totalPrice r.p.D W) (totalPrice r.p.D W)/n))
      (terminalGraph k A G) (terminalGraph k U T) := by
  let d := sampledBand k r.p.p.le (r.p.loops n A a) g.2.1 z
  let e := sampledBand k r.p.p.le (r.p.loops n U b) g.2.1 t
  have x : terminalGraph k A G = d.F := terminal_graph k r.p.p.le (r.p.loops n A a) g.2.1 z
  have y : terminalGraph k U T = e.F := terminal_graph k r.p.p.le (r.p.loops n U b) g.2.1 t
  have u : d.width = k := (sampled_fields k r.p.p.le (r.p.loops n A a) g.2.1 z).2.2
  have v : e.width = k := (sampled_fields k r.p.p.le (r.p.loops n U b) g.2.1 t).2.2
  have t₀ := congrArg₂ (Match (14*(spread r.p.s (totalPrice r.p.D W) (totalPrice r.p.D W)/n))) x y
  exact t₀.mpr (matching (s:=r.p.s) d e (u.trans v.symm) a b g.1 s)


theorem direct_compare (h : Ready r n) (a : A ∈ pool r n) (b : U ∈ pool r n)
    (d : Band A (price r)) (e : Band U (price r)) (m : d.width = e.width)
    (z : d.C₀ = 0) (w : e.C₀ = 0) (da : occupied d.H = periodicSpace A) (eb : occupied e.H = periodicSpace U)
    (s : 7*(spread r.p.s (price r) (price r)/n) < 1) :
    determinantFloor r.p n ≤ volumeRead A ∧ determinantFloor r.p n ≤ volumeRead U ∧
    ∀ f g : Site n → ℝ, unitTest f → unitTest g → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      |normalized U f g - normalized A f g| ≤ variation r n := by
  obtain ⟨_,_,_,_,_,_,pair,_⟩ := native_pair r.p.s h.start d a
  obtain ⟨u,hu,v,hv,eu,ev,pu,pv,_⟩ := pair
  have p : Frame (missing d.F) u v := ⟨hu,hv,eu,ev,pu,pv⟩
  obtain ⟨l,j,p',_,_,k⟩ := (matching (s:=r.p.s) d e m a b h.start s).compare u v p
  obtain ⟨x,y⟩ := frame_identity (d:=d) r.p.s h.start a r.p.hc r.p.small z da p
  obtain ⟨x',y'⟩ := frame_identity (d:=e) r.p.s h.start b r.p.hc r.p.small w eb p'
  refine ⟨x,x',fun f g i j' r₀ m₀ => ?_⟩
  rw [y' f g r₀ m₀,y f g r₀ m₀]
  exact (abs_norm_sub_norm_le _ _).trans (k f g i j')

theorem fine_data {β D : ℝ} (h : twistedGauge β A ≠ 0) (q : 0 ≤ D)
    (t : loops (seam A) (D*(n:ℝ)⁻¹^2)) :
    let d := fineBand h q t
    d.width = 0 ∧ d.C₀ = 0 ∧ occupied d.H = periodicSpace A := by
  have e : (fineBand h q t).H = fineOccupied (seam A) 1 := rfl
  exact ⟨rfl,rfl,congrArg occupied e⟩

theorem normalized_compare (h : Ready r n) (a : A ∈ pool r n) (b : U ∈ pool r n)
    (s : 7*(spread r.p.s (price r) (price r)/n) < 1) :
    determinantFloor r.p n ≤ volumeRead A ∧ determinantFloor r.p n ≤ volumeRead U ∧
    ∀ f g : Site n → ℝ, unitTest f → unitTest g → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      |normalized U f g - normalized A f g| ≤ variation r n := by
  let d := fineBand (gauge_on_pool r (le_refl 0) h a).2 r.p.p.le (r.p.loops n A a)
  let e := fineBand (gauge_on_pool r (le_refl 0) h b).2 r.p.p.le (r.p.loops n U b)
  have x := fine_data (gauge_on_pool r (le_refl 0) h a).2 r.p.p.le (r.p.loops n A a)
  have y := fine_data (gauge_on_pool r (le_refl 0) h b).2 r.p.p.le (r.p.loops n U b)
  exact direct_compare h a b d e (x.1.trans y.1.symm) x.2.1 y.2.1 x.2.2 y.2.2 s

theorem uniform_read (r : Reference) {η : ℝ} (p : 0 < η) :
    ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → Ready r n →
      ∀ A ∈ pool r n, ∀ U ∈ pool r n, ∀ f g : Site n → ℝ,
        unitTest f → unitTest g → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
          |normalized U f g - normalized A f g| < η := by
  obtain ⟨N,g⟩ := comparison_after r.p.s (price r) (price r) p
  refine ⟨N,fun n _ b h _ a _ q f k i j l m => ?_⟩
  exact ((normalized_compare h a q (g n b).1).2.2 f k i j l m).trans_lt (g n b).2

#print axioms XuGap.MagneticGrid.WilsonPatch.price
#print axioms XuGap.MagneticGrid.WilsonPatch.variation
#print axioms XuGap.MagneticGrid.WilsonPatch.stationary_match
#print axioms XuGap.MagneticGrid.WilsonPatch.direct_compare
#print axioms XuGap.MagneticGrid.WilsonPatch.fine_data
#print axioms XuGap.MagneticGrid.WilsonPatch.normalized_compare
#print axioms XuGap.MagneticGrid.WilsonPatch.uniform_read

end XuGap.MagneticGrid.WilsonPatch
