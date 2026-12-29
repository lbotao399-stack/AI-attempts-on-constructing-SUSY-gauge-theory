import OrbitWeights

/-!
# Finite moving rows for the separated test, the rotated coefficient and its Ward variation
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

variable {G E F Y I J₀ α : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup Y] [Module ℂ Y] {l : Filter α}
    {P : Separated I E} {Q : Separated J₀ F}
    {M : MovingProbes P l} {N : MovingProbes Q l}
    {R₀ : NeutralRing G E F Y} {m₀ : E →ₗ[ℂ] ℂ}

variable {ι : Type*} {s : Filter ι} {z : ι → ℂ}
variable {T : OrbitIdentity R₀ Q m₀} {A : TestRows M} {B : TestRows N}

structure OrbitRows (T : OrbitIdentity R₀ Q m₀) (A : TestRows M) (B : TestRows N)
    (s : Filter ι) (z : ι → ℂ) where
  commonTest : Fin T.size → I → α → ℂ
  field : Fin T.size → α → E
  contact : α → E
  move : J₀ → I
  common : ∀ k, T.test k = none → ∀ i ∈ A.indices,
    Tendsto (fun r => commonTest k i r - M.read r i (field k r)) l (𝓝 0)
  rotated : ∀ k, T.test k = none → ∀ i ∈ A.indices,
    Tendsto (fun r => commonTest k i r - M.read r i (R₀.act (T.turn k) (contact r))) l (𝓝 0)
  periodic : ∀ k, T.test k = none →
    Tendsto (fun x : α × ι => z x.2 - m₀ (field k x.1)) (l.curry s) (𝓝 0)
  ward : ∀ j ∈ B.indices, ∀ x, ∀ᶠ r in l, N.read r j (R₀.q x) = -M.read r (move j) x
  spectator : ∀ k, T.test k ≠ none → ∀ j ∈ B.indices,
    Tendsto (fun r => commonTest k (move j) r -
      M.read r (move j) (R₀.act (T.turn k) (contact r))) l (𝓝 0)
  chiral : ∀ k, T.test k ≠ none → ∀ j ∈ B.indices,
    Tendsto (commonTest k (move j)) l (𝓝 0)

variable (H : OrbitRows T A B s z)

theorem OrbitRows.ward_all {j : J₀} (hj : j ∈ B.indices) :
    ∀ᶠ r in l, ∀ x, N.read r j (R₀.q x) = -M.read r (H.move j) x := by
  let b := Module.finBasis ℂ E
  have h := eventually_all.mpr fun i => H.ward j hj (b i)
  filter_upwards [h] with r hr
  have u : (N.read r j).comp R₀.q = -M.read r (H.move j) := b.ext hr
  exact fun x => LinearMap.congr_fun u x

theorem OrbitRows.close (k : Fin T.size) (hk : T.test k ≠ none) :
    Tendsto (fun r => R₀.q (R₀.act (T.turn k) (H.contact r))) l (𝓝 0) := by
  apply B.zero
  intro j hj
  have h := (H.spectator k hk j hj).sub (H.chiral k hk j hj)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [H.ward_all hj] with r u
  rw [u,sub_right_comm,sub_self,zero_sub]

theorem OrbitRows.align (k : Fin T.size) (hk : T.test k = none) :
    Tendsto (fun r => H.field k r - R₀.act (T.turn k) (H.contact r)) l (𝓝 0) := by
  apply A.zero
  intro i hi
  simpa only [map_sub,sub_sub_sub_cancel_left,sub_zero] using
    (H.rotated k hk i hi).sub (H.common k hk i hi)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.OrbitRows.ward_all
#print axioms XuGap.MagneticGrid.OrbitRows.close
#print axioms XuGap.MagneticGrid.OrbitRows.align
