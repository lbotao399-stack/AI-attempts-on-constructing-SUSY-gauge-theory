import CompactPlantDensity
/-! The compact physical word span approximates every actual H^N
domain vector in all graph coordinates H^j, 0≤j≤N simultaneously.
No extra domain-density or heat-core hypothesis is introduced. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace SchwartzMap
open Filter Set Paper.CanonicalOS Step19Prep.Generator Step19Prep.Spectral
open Step18.Canonical Step19Prep.Actual
namespace Step19Prep.HeatCore
variable {S : Hierarchy} {R : LabelReflection} {axis : Fin 4} {u : ℝ}
variable {G : YM.Kernel.Gram (halfGram S actualJointTensor R axis u)}
variable {h : CorrelationInput axis u (halfGram S actualJointTensor R axis u)}
variable (F : TranslationFlow G h.translations)

/-- The stack of graph coordinates is approximated with a single
finite compact-word sum. Compact support and density come from the
actual halfGram source, not an unspecified dense subspace. -/
theorem compactPlant_graph_core (N : ℕ) (x : (energyPower F N).domain)
    (ε : ℝ) (hε : 0<ε) :
    ∃ y : G.H, y∈compactPlantSpan (G:=G) ∧
      ∀ n≤N, ∃ a : (energyPower F n).domain, ∃ b : (energyPower F n).domain,
        (a:G.H)=(x:G.H) ∧ (b:G.H)=y ∧
        ‖energyPower F n b-energyPower F n a‖<ε := by
  let a (n : Fin (N+1)) : (energyPower F n.val).domain :=
    ⟨x,energyPower_domain_anti F (Nat.le_of_lt_succ n.isLt) x.property⟩
  let L (n : Fin (N+1)) := energyPower F n.val (a n)
  have hh : ∀ n : Fin (N+1), Tendsto
      (fun t : ℝ≥0=>dist (F.E t (L n)) (L n)) (𝓝[>] 0) (𝓝 0) := by
    intro n
    have he : ContinuousAt (fun t : ℝ≥0=>dist (F.E t (L n)) (L n)) 0 :=
      ((F.time_strong (L n)).continuousAt (x:=0)).dist
      (continuousAt_const (y:=L n))
    have ht := he.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ≥0)))
    simpa only [F.time_zero,ContinuousLinearMap.id_apply,dist_self] using ht
  have ht' : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, ∀ n : Fin (N+1), dist (F.E t (L n)) (L n)<ε/2 :=
    eventually_all.mpr (fun n=>(hh n).eventually_lt_const (by positivity))
  obtain ⟨t,ht,htp⟩ := (ht'.and self_mem_nhdsWithin).exists
  have ht0 : 0<t := htp
  haveI : NeBot (𝓝[(compactPlantSpan (G:=G):Set G.H)] (x:G.H)) :=
    mem_closure_iff_nhdsWithin_neBot.mp ((compactPlantSpan_dense G) x)
  have hz' : ∀ᶠ z : G.H in 𝓝[(compactPlantSpan (G:=G):Set G.H)] (x:G.H),
      ∀ n : Fin (N+1), dist (heatPowerOp F (t:ℝ) n.val z) (heatPowerOp F (t:ℝ) n.val x)<ε/2 := by
    apply eventually_all.mpr
    intro n
    have he : ContinuousAt (fun z : G.H=>dist (heatPowerOp F (t:ℝ) n.val z) (heatPowerOp F (t:ℝ) n.val x)) (x:G.H) :=
      ((heatPowerOp F (t:ℝ) n.val).continuous.continuousAt (x:=(x:G.H))).dist
      (continuousAt_const (y:=heatPowerOp F (t:ℝ) n.val x))
    have hlim : Tendsto (fun z=>dist (heatPowerOp F (t:ℝ) n.val z) (heatPowerOp F (t:ℝ) n.val x))
        (𝓝[(compactPlantSpan (G:=G):Set G.H)] (x:G.H)) (𝓝 0) := by
      simpa only [dist_self] using he.tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.eventually_lt_const (by positivity)
  obtain ⟨z,hz,hzm⟩ := (hz'.and self_mem_nhdsWithin).exists
  refine ⟨F.E t z,compactPlantSpan_time F t hzm,?_⟩
  intro n hn
  let i : Fin (N+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  obtain ⟨b,hb,hbe⟩ := heat_power_graph F t ht0 n z
  obtain ⟨c,hc,hce⟩ := heat_power_graph F t ht0 n (x:G.H)
  obtain ⟨d,hd,hde⟩ := energyPower_time_domain F t n (a i)
  have heq : c=d := Subtype.ext (hc.trans hd.symm)
  have hmid : heatPowerOp F (t:ℝ) n x = F.E t (L i) := by
    rw [←hce,heq,hde]
  refine ⟨a i,b,rfl,hb,?_⟩
  rw [hbe,←dist_eq_norm]
  have h1 := hz i
  change dist (heatPowerOp F (t:ℝ) n z) (heatPowerOp F (t:ℝ) n x)<ε/2 at h1
  rw [hmid] at h1
  have h2 := ht i
  have h3 := dist_triangle (heatPowerOp F (t:ℝ) n z) (F.E t (L i)) (L i)
  change dist (heatPowerOp F (t:ℝ) n z) (L i)<ε
  linarith

end Step19Prep.HeatCore
