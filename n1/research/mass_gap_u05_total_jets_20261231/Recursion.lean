import TotalJets.Splitting
import TotalJets.Products

/-! # One covariant extension step and the induction -/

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

/-! The complement gets its prescribed value exactly, with no approximation. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}


def patch (p : Module.End ℂ Label) (A B : Label →ₗ[ℂ] Fam) : Label →ₗ[ℂ] Fam :=
  (A ∘ₗ p) + B ∘ₗ (LinearMap.id - p)

theorem patch_apply (p : Module.End ℂ Label) (A B : Label →ₗ[ℂ] Fam) (W : Label) :
    patch p A B W = A (p W) + B (W - p W) := rfl

theorem patch_ker (hW : p W = 0) : patch p A B W = B W := by
  rw [patch_apply, hW, map_zero, zero_add, sub_zero]

theorem patch_on (s : Split n p) (hW : W ∈ cover n) : patch p A B W = A W := by
  rw [patch_apply, s.fix _ hW, sub_self, map_zero, add_zero]

theorem patch_sym (s : Split n p) (g : Prescribes n T A)
    (hT : Sym T) (hB : Sym B) : Sym (patch p A B) := by
  constructor
  · intro a V
    rw [patch_apply, patch_apply, s.refl, ← map_sub, g.refl hT a (s.onto V), hB.r, map_add]
  intro V
  rw [patch_apply, patch_apply, s.par, ← map_sub, g.par hT (s.onto V), hB.p, map_add]

theorem patch_old (s : Split n p) (g : Prescribes n T A) (hV : V ∈ Label.dim (n + 1)) :
    patch p A B V = T V := by
  rw [patch_on s (old_covered n hV)]
  have e := g V hV 0 (zero_mem _)
  rwa [map_zero, add_zero, map_zero, add_zero] at e

theorem patch_new (s : Split n p) (g : Prescribes n T A) (hV : V ∈ Label.dim n)
    (μ : Fin 4) : patch p A B (D μ V) = S μ (T V) := by
  have u := single_mem μ hV
  have hc : D μ V ∈ cover n :=
    in_cover.mpr ⟨0,zero_mem _,_,u,by rw [zero_add,divD_single]⟩
  rw [patch_on s hc]
  have e := g 0 (zero_mem _) _ u
  rwa [zero_add, divD_single, map_zero, zero_add, divS_single] at e

theorem Prescribes.good (g : Prescribes n T A) (hT : IsRen tr T) (hV : V ∈ cover n) :
    OneMap.Good tr (n + 2) (A V) := by
  obtain ⟨W,hW,U,hU,rfl⟩ := in_cover.mp hV
  rw [g W hW U hU]
  exact OneMap.Good.add (good_raise (hT _ _ hW) (by omega)) (divS_good hT hU)

/-! The consistency condition is equivalent to one actual covariant extension. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}


theorem patch_good (s : Split n p) (g : Prescribes n T A) (hT : IsRen tr T)
    (hB : IsRen tr B) : IsRen tr (patch p A B) := by
  intro m V hV
  by_cases hm : m ≤ n + 1
  · rw [patch_old s g (OneMap.dim_mono hm hV)]
    exact hT m V hV
  have hp := cover_le n (s.onto V)
  have hk : n + 2 ≤ m := by omega
  rw [patch_apply]
  exact OneMap.Good.add (good_raise (g.good hT (s.onto V)) hk)
    (hB m _ (sub_mem hV (OneMap.dim_mono hk hp)))

theorem patch_stage (s : Split n p) (g : Prescribes n T A) (hT : Stage tr (n + 1) T)
    (hB : IsRen tr B) : Stage tr (n + 2) (patch p A B) := by
  refine ⟨patch_good s g hT.good hB, fun m hm V hV μ => ?_⟩
  rw [patch_new s g (OneMap.dim_mono (by omega : m ≤ n) hV),
    patch_old s g (OneMap.dim_mono (by omega : m ≤ n + 1) hV)]

def Extends (n : ℕ) (T A : Label →ₗ[ℂ] Fam) : Prop :=
  ∀ V ∈ Label.dim (n + 1), A V = T V

theorem must_consist (h : Stage tr (n + 2) A) (e : Extends n T A) :
    Consistent n T := by
  intro U hU
  have d : divD U ∈ Label.dim (n + 1) := hU.2
  rw [← e _ d, divD_apply, divS_apply, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have t := mem_vec.mp (show U ∈ vec n from hU.1) μ
  rw [h.rule n le_rfl _ t μ, e _ (OneMap.dim_mono (Nat.le_succ n) t)]

theorem step_iff (s : Split n p) (h : Stage tr (n + 1) T) (hT : Sym T)
    (b : IsRen tr B) (hB : Sym B) :
    Consistent n T ↔ ∃ A, Stage tr (n + 2) A ∧ Sym A ∧ Extends n T A ∧
      ∀ V, p V = 0 → A V = B V := by
  constructor
  · intro hc
    obtain ⟨A,g⟩ := consistent_iff.mp hc
    exact ⟨_, patch_stage s g h b, patch_sym s g hT hB, fun _ hV => patch_old s g hV,
      fun _ hV => patch_ker hV⟩
  rintro ⟨A,hA,_,e,_⟩
  exact must_consist hA e

/-! Choose new field data independently at each half-weight. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}


def Splits (q : ℕ → Module.End ℂ Label) : Prop := ∀ n, Split n (q n)

theorem splits_exist : ∃ q, Splits q := by
  choose q hq using exists_split
  exact ⟨q,hq⟩

def Seeds (J : ℕ → Renormalization tr) : Prop := ∀ n, OneMap.Covariant (J n)

theorem Seeds.symm (h : Seeds J) (n : ℕ) : Sym (fam (J n)) :=
  ⟨(h n).refl,(h n).par⟩

structure Tower (q : ℕ → Module.End ℂ Label) (J : ℕ → Renormalization tr)
    (M : ℕ → Label →ₗ[ℂ] Fam) : Prop where
  start : M 0 = fam (J 0)
  stages : ∀ n, Stage tr (n + 1) (M n)
  sym : ∀ n, Sym (M n)
  agree : ∀ n, Extends n (M n) (M (n + 1))
  new : ∀ n V, q n V = 0 → M (n + 1) V = fam (J (n + 1)) V

/-- No relationship between the seeds at distinct levels is required. -/
theorem Syzygies.tower (s : Syzygies) (sp : Splits q) (b : Seeds J) : ∃ M, Tower q J M := by
  let X (n : ℕ) := {T : Label →ₗ[ℂ] Fam // Stage tr (n + 1) T ∧ Sym T}
  have step : ∀ n (x : X n), ∃ y : X (n + 1), Extends n x.val y.val ∧
      ∀ V, q n V = 0 → y.val V = fam (J (n + 1)) V := by
    intro n x
    obtain ⟨A,ha,hc,he,hv⟩ := (step_iff (sp n) x.property.1 x.property.2
      (isRen_fam (J (n+1))) (b.symm _)).mp (s.consistent x.property.1)
    exact ⟨⟨A,ha,hc⟩,he,hv⟩
  choose f hf using step
  let a : X 0 := ⟨_,initial (J 0),b.symm 0⟩
  let x : (n : ℕ) → X n := Nat.rec (motive := X) a f
  refine ⟨fun n => (x n).val, by simp [x,a], fun n => (x n).property.1, fun n => (x n).property.2,
    fun n => (hf n (x n)).1, fun n => (hf n (x n)).2⟩

#print axioms TotalJets.patch
#print axioms TotalJets.patch_apply
#print axioms TotalJets.patch_ker
#print axioms TotalJets.patch_on
#print axioms TotalJets.patch_sym
#print axioms TotalJets.patch_old
#print axioms TotalJets.patch_new
#print axioms TotalJets.Prescribes.good
#print axioms TotalJets.patch_good
#print axioms TotalJets.patch_stage
#print axioms TotalJets.Extends
#print axioms TotalJets.must_consist
#print axioms TotalJets.step_iff
#print axioms TotalJets.Splits
#print axioms TotalJets.splits_exist
#print axioms TotalJets.Seeds
#print axioms TotalJets.Seeds.symm
#print axioms TotalJets.Tower
#print axioms TotalJets.Syzygies.tower

end TotalJets
end
