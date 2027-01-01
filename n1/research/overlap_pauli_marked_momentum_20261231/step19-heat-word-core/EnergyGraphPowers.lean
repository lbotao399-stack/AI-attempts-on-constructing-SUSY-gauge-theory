import HeatGraphProfiles
/-! Successive powers of the actual unbounded generator, with their
literal pullback domains (not an unrelated bounded approximation). -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace
open Filter Set Paper.CanonicalOS Step19Prep.Generator Step19Prep.Spectral
namespace Step19Prep.HeatCore
variable {W V : Type} [AddCommGroup V] [TopologicalSpace V]
variable {K : W→W→ℂ} {S : YM.Kernel.Gram K} {P : TranslationInput W V K}
variable (F : TranslationFlow S P)

def nextDomain (g : S.H→ₗ.[ℂ] S.H) : Submodule ℂ S.H :=
  ((generator F).domain.comap g.toFun).map g.domain.subtype

theorem nextDomain_le (g : S.H→ₗ.[ℂ] S.H) : nextDomain F g ≤ g.domain := by
  rintro x ⟨y,_,rfl⟩
  exact y.property

def nextPower (g : S.H→ₗ.[ℂ] S.H) : S.H→ₗ.[ℂ] S.H :=
  let j : nextDomain F g →ₗ[ℂ] g.domain := Submodule.inclusion (nextDomain_le F g)
  let L : nextDomain F g →ₗ[ℂ] S.H := g.toFun.comp j
  { domain := nextDomain F g
    toFun := (generator F).toFun.comp (L.codRestrict (generator F).domain (by
      intro x
      obtain ⟨y,hy,he⟩ := x.property
      have hEq : j x=y := Subtype.ext he.symm
      change g (j x) ∈ (generator F).domain
      rw [hEq]
      exact hy)) }

theorem nextPower_graph (g : S.H→ₗ.[ℂ] S.H) (x : (nextPower F g).domain) :
    ∃ y : g.domain, ∃ z : (generator F).domain,
      (y:S.H)=(x:S.H) ∧ (z:S.H)=g y ∧ nextPower F g x=generator F z := by
  let j : nextDomain F g →ₗ[ℂ] g.domain := Submodule.inclusion (nextDomain_le F g)
  let y := j x
  have hy : g y∈(generator F).domain := by
    obtain ⟨w,hw,he⟩ := x.property
    have hEq : y=w := Subtype.ext he.symm
    rw [hEq]
    exact hw
  exact ⟨y,⟨g y,hy⟩,rfl,rfl,rfl⟩

theorem nextPower_from_graph (g : S.H→ₗ.[ℂ] S.H) (y : g.domain)
    (hy : g y∈(generator F).domain) :
    ∃ x : (nextPower F g).domain, (x:S.H)=(y:S.H) ∧
      nextPower F g x=generator F ⟨g y,hy⟩ := by
  let x : (nextPower F g).domain := ⟨y,⟨y,hy,rfl⟩⟩
  obtain ⟨w,z,hw,hz,he⟩ := nextPower_graph F g x
  have hw' : w=y := Subtype.ext hw
  subst w
  have hz' : z=(⟨g y,hy⟩:(generator F).domain) := Subtype.ext hz
  exact ⟨x,rfl,he.trans (congrArg (generator F) hz')⟩

def energyPower : ℕ→S.H→ₗ.[ℂ] S.H
  | 0 => (LinearMap.id : S.H→ₗ[ℂ] S.H).toPMap (⊤ : Submodule ℂ S.H)
  | n+1 => nextPower F (energyPower n)

theorem energyPower_zero_apply (x : S.H) :
    ∃ y : (energyPower F 0).domain,(y:S.H)=x ∧ energyPower F 0 y=x :=
  ⟨⟨x,Submodule.mem_top⟩,rfl,rfl⟩

theorem energyPower_domain_anti :
    Antitone (fun n=> (energyPower F n).domain) := by
  apply antitone_nat_of_succ_le
  exact fun n=>nextDomain_le F (energyPower F n)

theorem heat_power_graph (t : ℝ≥0) (ht : 0<t) (n : ℕ) (y : S.H) :
    ∃ x : (energyPower F n).domain,(x:S.H)=F.E t y ∧
      energyPower F n x=heatPowerOp F (t:ℝ) n y := by
  induction n with
  | zero =>
    obtain ⟨x,hx,he⟩ := energyPower_zero_apply F (F.E t y)
    exact ⟨x,hx,he.trans (by rw [heatPower_zero F t ht])⟩
  | succ n ih =>
    obtain ⟨x,hx,he⟩ := ih
    have ht' : 0<(t:ℝ) := by exact_mod_cast ht
    obtain ⟨z,hz,hg⟩ := heatPower_generator_step F ht' n y
    have hp : energyPower F n x∈(generator F).domain := by
      rw [he,←hz]
      exact z.property
    obtain ⟨w,hw,hp'⟩ := nextPower_from_graph F (energyPower F n) x hp
    have hzz : (⟨energyPower F n x,hp⟩:(generator F).domain)=z :=
      Subtype.ext (he.trans hz.symm)
    exact ⟨w,hw.trans hx,hp'.trans (by rw [hzz,hg])⟩

def energySmoothDomain : Submodule ℂ S.H := ⨅ n, (energyPower F n).domain

theorem heat_mem_smooth (t : ℝ≥0) (ht : 0<t) (y : S.H) :
    F.E t y∈energySmoothDomain F := by
  rw [energySmoothDomain,Submodule.mem_iInf]
  intro n
  obtain ⟨x,hx,_⟩ := heat_power_graph F t ht n y
  rw [←hx]
  exact x.property

theorem energyPower_time_domain (t : ℝ≥0) (n : ℕ) (x : (energyPower F n).domain) :
    ∃ z : (energyPower F n).domain, (z:S.H)=F.E t (x:S.H) ∧
      energyPower F n z=F.E t (energyPower F n x) := by
  induction n with
  | zero =>
    exact energyPower_zero_apply F (F.E t (x:S.H))
  | succ n ih =>
    obtain ⟨y,w,hy,hw,hg⟩ := nextPower_graph F (energyPower F n) x
    obtain ⟨z,hz,he⟩ := ih y
    obtain ⟨v,hv,hH⟩ := generator_time_domain F t w
    have hp : energyPower F n z∈(generator F).domain := by
      rw [he,←hw,←hv]
      exact v.property
    obtain ⟨a,ha,hp'⟩ := nextPower_from_graph F (energyPower F n) z hp
    have htest : (⟨energyPower F n z,hp⟩:(generator F).domain)=v :=
      Subtype.ext (he.trans (by rw [hv,hw]))
    exact ⟨a,ha.trans (hz.trans (congrArg (F.E t) hy)),
      hp'.trans (by rw [htest,hH]; change F.E t (generator F w)=F.E t (nextPower F (energyPower F n) x); rw [hg])⟩

end Step19Prep.HeatCore
