import TotalJets.Contraction
import TotalJets.Extension

/-! # A single assignment for arbitrary independent gluino data -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open GoT hiding eps
open LatticeDag LatticeDag.OneMap DerivativeFields
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ}

/-! Choose independent columns respecting both field content and the five geometric symmetries. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}


theorem divD_Z (U : Current) : divD (each Z U) = Z (divD U) := by
  simp only [divD_apply,each_apply,map_sum,Z_D]

theorem Z_vec (h : U ∈ vec n) : each Z U ∈ vec n :=
  mem_vec.mpr fun μ => Z_level (mem_vec.mp h μ)

theorem Z_cover (h : V ∈ cover n) : Z V ∈ cover n := by
  obtain ⟨W,hW,U,hU,rfl⟩ := in_cover.mp h
  exact in_cover.mpr ⟨_,Z_level hW,_,Z_vec hU,by rw [divD_Z,map_add]⟩

def respecting (p : Module.End ℂ Label) : Module.End ℂ Label :=
  (Z ∘ₗ p ∘ₗ Z) + (LinearMap.id - Z) ∘ₗ p ∘ₗ (LinearMap.id - Z)

theorem respecting_apply (p : Module.End ℂ Label) (V : Label) :
    respecting p V = Z (p (Z V)) + (p (V - Z V) - Z (p (V - Z V))) := rfl

theorem respecting_Z (p : Module.End ℂ Label) (V : Label) :
    respecting p (Z V) = Z (respecting p V) := by
  rw [respecting_apply, respecting_apply,Z_idem,sub_self,map_zero,map_zero,
    sub_self,add_zero,map_add,Z_idem,map_sub,Z_idem,sub_self,add_zero]

theorem Split.respecting (s : Split n p) : Split n (TotalJets.respecting p) := by
  constructor
  · intro V
    rw [respecting_apply]
    exact add_mem (Z_cover (s.onto _)) (sub_mem (s.onto _) (Z_cover (s.onto _)))
  · intro V hV
    rw [respecting_apply, s.fix _ (Z_cover hV), s.fix _ (sub_mem hV (Z_cover hV)),
      Z_idem, map_sub,Z_idem,sub_self,sub_zero,add_sub_cancel]
  · intro a V
    rw [respecting_apply,respecting_apply,Z_refl,← map_sub,s.refl,s.refl,
      Z_refl,Z_refl,map_add,map_sub (lrefl a)]
  intro V
  rw [respecting_apply,respecting_apply,Z_par,← map_sub,s.par,s.par,
    Z_par,Z_par,map_add,map_sub lpar]

def Aligned (q : ℕ → Module.End ℂ Label) : Prop :=
  Splits q ∧ ∀ n V, q n (Z V) = Z (q n V)

theorem aligned_exists : ∃ q, Aligned q := by
  obtain ⟨q,h⟩ := splits_exist
  exact ⟨_,fun n => (h n).respecting,fun n => respecting_Z (q n)⟩

/-! The full compatibility problem for the next stage reduces to pure gauge data. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}


/-- The derivative law asked only on the labels represented by curvature words. -/
def GaugeLaw (B : Label →ₗ[ℂ] Fam) : Prop :=
  ∀ μ V, B (D μ (Z V)) = S μ (B (Z V))

/-- The stage has already settled the values on all pure gauge labels. -/
def Fixed (B T : Label →ₗ[ℂ] Fam) : Prop := ∀ V, T (Z V) = B (Z V)

theorem GaugeLaw.div (g : GaugeLaw B) (e : Fixed B T) (U : Current) :
    T (divD (each Z U)) = divS T (each Z U) := by
  rw [divD_Z,e,divD_apply,map_sum,map_sum,divS_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Z_D,g μ,each_apply,e]

theorem Stage.consistent (s : Stage tr (n + 1) T) (g : GaugeLaw B) (e : Fixed B T) :
    Consistent n T := by
  intro U h
  have key := s.descend (remove_gluinos h)
  rw [map_sub,map_sub,map_sub,g.div e] at key
  exact sub_left_inj.mp key

theorem Prescribes.on_Z (a : Prescribes n T A) (g : GaugeLaw B) (e : Fixed B T)
    (h : W ∈ cover n) : A (Z W) = B (Z W) := by
  obtain ⟨V,hV,U,hU,rfl⟩ := in_cover.mp h
  rw [map_add,← divD_Z,a _ (Z_level hV) _ (Z_vec hU),← g.div e,divD_Z,e,e,map_add]

theorem patch_fixed {C : Label →ₗ[ℂ] Fam}
    (s : Aligned q) (a : Prescribes n T A) (g : GaugeLaw B)
    (e : Fixed B T) (b : Fixed B C) : Fixed B (patch (q n) A C) := by
  intro V
  rw [patch_apply, s.2 n, ← map_sub, a.on_Z g e ((s.1 n).onto V), b, ← map_add,
    ← map_add, add_sub_cancel]

/-! Arbitrary positive-degree prescriptions can coexist with any fixed pure-curvature solution. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}


theorem GaugeLaw.tower (g : GaugeLaw B) (sp : Aligned q) (b : Seeds J)
    (e : ∀ n, Fixed B (fam (J n))) : ∃ M, Tower q J M ∧ ∀ n, Fixed B (M n) := by
  let X (n : ℕ) := {T : Label →ₗ[ℂ] Fam // Stage tr (n+1) T ∧ Sym T ∧ Fixed B T}
  have step : ∀ n (x : X n), ∃ y : X (n + 1), Extends n x.val y.val ∧
      ∀ V, q n V = 0 → y.val V = fam (J (n + 1)) V := by
    intro n x
    obtain ⟨hT,hx,hf⟩ := x.property
    obtain ⟨A,a⟩ := consistent_iff.mp (hT.consistent g hf)
    have w := sp.1 n
    exact ⟨⟨_,patch_stage w a hT (isRen_fam (J (n+1))),patch_sym w a hx (b.symm _),
      patch_fixed sp a g hf (e _)⟩,fun _ hV => patch_old w a hV,fun _ hV => patch_ker hV⟩
  choose f hf using step
  let a : X 0 := ⟨_,initial (J 0),b.symm 0,e 0⟩
  let x : (n : ℕ) → X n := Nat.rec (motive := X) a f
  exact ⟨fun n => (x n).val,
    ⟨by simp [x,a],fun n => (x n).property.1,fun n => (x n).property.2.1,
      fun n => (hf n (x n)).1,fun n => (hf n (x n)).2⟩,fun n => (x n).property.2.2⟩

def Solves (q : ℕ → Module.End ℂ Label) (J : ℕ → Renormalization tr)
    (B : Label →ₗ[ℂ] Fam) (R : Renormalization tr) : Prop :=
  Compatible R ∧ OneMap.Covariant R ∧ Matches q J R ∧ Fixed B (fam R)

theorem completion_iff (sp : Aligned q) (b : Seeds J)
    (e : ∀ n, Fixed B (fam (J n))) : GaugeLaw B ↔ ∃! R, Solves q J B R := by
  constructor
  · intro g
    obtain ⟨M,h,pin⟩ := g.tower sp b e
    obtain ⟨R,r⟩ := h.glue
    have c := h.compatible r
    have m := h.matching r
    refine ⟨R,⟨c,h.covariant r,m,?_⟩,fun _ d => matches_unique sp.1 c m d.1 d.2.2.1⟩
    intro V
    obtain ⟨n,hV⟩ := OneMap.exists_dim V
    rw [r n _ (Z_level (OneMap.dim_mono (Nat.le_succ _) hV)),pin n V]
  rintro ⟨R,⟨c,_,_,pin⟩,_⟩ μ V
  rw [← Z_D,← pin,← pin,Z_D,c]

/-! Actual prescribed input only on the independent positive-gluino columns. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}


def mix (B T : Label →ₗ[ℂ] Fam) : Label →ₗ[ℂ] Fam := patch Z B T

theorem mix_good (h : IsRen tr B) (g : IsRen tr T) : IsRen tr (mix B T) :=
  fun n _ hV => (h _ _ (Z_level hV)).add (g n _ (sub_mem hV (Z_level hV)))

theorem mix_fixed (B T : Label →ₗ[ℂ] Fam) : Fixed B (mix B T) := by
  intro V
  rw [mix,patch_apply,Z_idem,sub_self,map_zero,add_zero]

theorem mix_sym (h : Sym B) (g : Sym T) : Sym (mix B T) := by
  constructor
  · intro a V
    rw [mix,patch_apply,patch_apply,Z_refl,← map_sub,h.r,g.r,map_add]
  intro V
  rw [mix,patch_apply,patch_apply,Z_par,← map_sub,h.p,g.p,map_add]

def Requested (q : ℕ → Module.End ℂ Label) (J : ℕ → Renormalization tr)
    (R : Renormalization tr) : Prop :=
  ∀ n, ∀ V ∈ Label.dim (n+2), Z V = 0 → q n V = 0 →
    fam R V = fam (J (n+1)) V

theorem with_gauge (sp : Aligned q) (b : Seeds J) (h : IsRen tr B)
    (g : Sym B) (e : GaugeLaw B) :
    ∃ R, Compatible R ∧ OneMap.Covariant R ∧ Fixed B (fam R) ∧ Requested q J R := by
  choose L hl using fun n => (mix_good h (isRen_fam (J n))).exists_ren
  have inputs : Seeds L := by
    intro n
    have d : Sym (fam (L n)) := by rw [hl n]; exact mix_sym g (b.symm _)
    exact ⟨d.r,d.p⟩
  have pin : ∀ n, Fixed B (fam (L n)) := by
    intro n
    rw [hl]
    exact mix_fixed _ _
  obtain ⟨R,⟨c,d,m,f⟩,_⟩ := (completion_iff sp inputs pin).mp e
  refine ⟨R,c,d,f,fun n V hV hv u => ?_⟩
  rw [m.new n V hV u,hl,mix,patch_ker hv]

theorem arbitrary_gluinos (sp : Aligned q) (b : Seeds J) :
    ∃ R : Renormalization tr, Compatible R ∧ OneMap.Covariant R ∧
      (∀ V, fam R (Z V) = 0) ∧ Requested q J R := by
  have g : IsRen tr 0 := by
    intro n V hV
    rw [LinearMap.zero_apply]
    exact ⟨fun _ _ _ => zero_mem _,fun γ l ε _ => ⟨0,fun _ _ => by simp [coeff]⟩⟩
  have h : Sym 0 := ⟨fun _ _ => (map_zero _).symm,fun _ => (map_zero _).symm⟩
  have e : GaugeLaw 0 := fun μ V => (map_zero (S μ)).symm
  exact with_gauge sp b g h e

#print axioms TotalJets.divD_Z
#print axioms TotalJets.Z_vec
#print axioms TotalJets.Z_cover
#print axioms TotalJets.respecting
#print axioms TotalJets.respecting_apply
#print axioms TotalJets.respecting_Z
#print axioms TotalJets.Split.respecting
#print axioms TotalJets.Aligned
#print axioms TotalJets.aligned_exists
#print axioms TotalJets.GaugeLaw
#print axioms TotalJets.Fixed
#print axioms TotalJets.GaugeLaw.div
#print axioms TotalJets.Stage.consistent
#print axioms TotalJets.Prescribes.on_Z
#print axioms TotalJets.patch_fixed
#print axioms TotalJets.GaugeLaw.tower
#print axioms TotalJets.Solves
#print axioms TotalJets.completion_iff
#print axioms TotalJets.mix
#print axioms TotalJets.mix_good
#print axioms TotalJets.mix_fixed
#print axioms TotalJets.mix_sym
#print axioms TotalJets.Requested
#print axioms TotalJets.with_gauge
#print axioms TotalJets.arbitrary_gluinos

end TotalJets
end
