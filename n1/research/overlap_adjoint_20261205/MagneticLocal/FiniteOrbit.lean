import MeshColumn

/-!
# A finite linear identity for the scalar in the neutral quotient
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

def orbitTest (R₀ : NeutralRing G E F Y) (Q : Separated J₀ F) (m₀ : E →ₗ[ℂ] ℂ)
    (g : G) : Option J₀ → (E × ℂ) →ₗ[ℂ] ℂ
  | none => LinearMap.snd ℂ E ℂ - (m₀.comp (R₀.act g)).comp (LinearMap.fst ℂ E ℂ)
  | some j => ((Q.eval j).comp (R₀.q.comp (R₀.act g))).comp (LinearMap.fst ℂ E ℂ)

structure OrbitIdentity (R₀ : NeutralRing G E F Y) (Q : Separated J₀ F) (m₀ : E →ₗ[ℂ] ℂ) where
  size : ℕ
  count : size ≤ finrank ℂ E + 1
  turn : Fin size → G
  test : Fin size → Option J₀
  coeff : Fin size → ℂ
  recover : ∀ (x : E) (z : ℂ), ∑ k, coeff k * orbitTest R₀ Q m₀ (turn k) (test k) (x,z) = z

variable [MeasurableMul G] [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem finite_orbit (R₀ : NeutralRing G E F Y) (Q : Separated J₀ F) (m₀ : E →ₗ[ℂ] ℂ)
    (ward : m₀.comp R₀.b = 0) : Nonempty (OrbitIdentity R₀ Q m₀) := by
  let L (g : G × Option J₀) := orbitTest R₀ Q m₀ g.1 g.2
  have h : LinearMap.snd ℂ E ℂ ∈ Submodule.span ℂ (Set.range L) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    rintro ⟨x,z⟩ u
    have w := (Submodule.mem_iInf _).mp u
    have hc (g : G) : R₀.q (R₀.act g x) = 0 := by
      apply Q.detects
      intro j
      rw [map_zero]
      exact LinearMap.mem_ker.mp (w (g,some j))
    have hm (g : G) : m₀ (R₀.act g x) = z :=
      (sub_eq_zero.mp (show z - m₀ (R₀.act g x) = 0 from LinearMap.mem_ker.mp (w (g,none)))).symm
    apply LinearMap.mem_ker.mpr
    exact R₀.local_constant (l:=(atTop : Filter ℕ)) (d:=fun _ => x)
      (fun g => by simp only [hc]; exact tendsto_const_nhds)
      (fun g => by simp only [hm, LinearMap.snd_apply]; exact tendsto_const_nhds) ward
  obtain ⟨f,hf,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range L)
  choose a ha using hf
  rw [← hs] at h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  refine ⟨⟨_,?_,fun k => (a k).1,fun k => (a k).2,c,?_⟩⟩
  · apply (Submodule.finrank_le _).trans
    change finrank ℂ (Module.Dual ℂ (E × ℂ)) ≤ _
    rw [Subspace.dual_finrank_eq,Module.finrank_prod,Module.finrank_self]
  intro x z
  have h := LinearMap.congr_fun hc (x,z)
  simp only [LinearMap.coeFn_sum,Finset.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.snd_apply] at h
  change ∑ k, c k * L (a k) (x,z) = z
  simp_rw [ha]
  exact h

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.finite_orbit
