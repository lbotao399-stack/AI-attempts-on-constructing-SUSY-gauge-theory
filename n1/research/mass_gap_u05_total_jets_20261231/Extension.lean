import TotalJets.Recursion

/-! # Existence and uniqueness from the first syzygies -/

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

/-! One renormalization at every half-weight and on every finite lattice. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}


/-- Only the independent coefficients of the seeds are prescribed.
All derivative coefficients are consequences. -/
structure Matches (q : ℕ → Module.End ℂ Label) (J : ℕ → Renormalization tr)
    (R : Renormalization tr) : Prop where
  start : ∀ V ∈ Label.dim 1, fam R V = fam (J 0) V
  new : ∀ n, ∀ V ∈ Label.dim (n + 2), q n V = 0 → fam R V = fam (J (n + 1)) V

def Patches (M : ℕ → Label →ₗ[ℂ] Fam) (T : Label →ₗ[ℂ] Fam) : Prop :=
  ∀ n, ∀ V ∈ Label.dim (n + 1), T V = M n V

theorem Tower.glue (h : Tower q J M) : ∃ R : Renormalization tr, Patches M (fam R) := by
  have key : ∀ n, ∀ V ∈ Label.dim (1 + n), M (n + 1) V = M n V := by
    intro n V hV
    rw [Nat.add_comm] at hV
    exact h.agree n V hV
  obtain ⟨T,g⟩ := OneMap.exists_glue 1 M key
  have t : Patches M T := by
    intro n V hV
    rw [Nat.add_comm] at hV
    exact g n V hV
  have ren : IsRen tr T := by
    intro n V hV
    rw [t n V (OneMap.dim_mono (Nat.le_succ _) hV)]
    exact (h.stages n).good _ _ hV
  obtain ⟨R',e⟩ := ren.exists_ren
  exact ⟨R',e.symm ▸ t⟩

theorem Tower.matching (h : Tower q J M) (g : Patches M (fam R)) : Matches q J R := by
  constructor
  · intro V hV
    rw [g 0 V hV,h.start]
  intro n V hV hv
  rw [g (n+1) V hV, h.new n V hv]

theorem Tower.covariant (h : Tower q J M) (g : Patches M (fam R)) : OneMap.Covariant R := by
  constructor
  · intro a V
    obtain ⟨n,hV⟩ := OneMap.exists_dim V
    have u := OneMap.dim_mono (Nat.le_succ _) hV
    rw [g n _ (lrefl_dim a u), g n _ u, (h.sym n).r]
  intro V
  obtain ⟨n,hV⟩ := OneMap.exists_dim V
  have u := OneMap.dim_mono (Nat.le_succ _) hV
  rw [g n _ (lpar_dim u), g n _ u, (h.sym n).p]

theorem Tower.compatible (h : Tower q J M) (g : Patches M (fam R)) : Compatible R := by
  intro μ V
  obtain ⟨n,hV⟩ := OneMap.exists_dim V
  rw [g (n+1) _ (D_level μ n V hV), g (n+1) V (OneMap.dim_mono (by omega) hV),
    (h.stages (n+1)).rule n le_rfl V hV μ]

theorem Syzygies.realize (s : Syzygies) (sp : Splits q) (b : Seeds J) :
    ∃ R, Compatible R ∧ OneMap.Covariant R ∧ Matches q J R := by
  obtain ⟨M,h⟩ := s.tower sp b
  obtain ⟨R,g⟩ := h.glue
  exact ⟨R,h.compatible g,h.covariant g,h.matching g⟩

/-! The values on the chosen independent columns determine the entire map. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {R' : Renormalization tr}


theorem Compatible.agree_cover (h : Compatible R) (h' : Compatible R')
    (e : Extends n (fam R) (fam R')) (hW : W ∈ cover n) : fam R' W = fam R W := by
  obtain ⟨V,hV,U,hU,rfl⟩ := in_cover.mp hW
  rw [map_add,map_add,e V hV, divD_apply, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [h μ, h' μ, e _ (OneMap.dim_mono (Nat.le_succ n) (mem_vec.mp hU μ))]

theorem Matches.agree (sp : Splits q)
    (h : Compatible R) (a : Matches q J R) (h' : Compatible R') (a' : Matches q J R')
    (n : ℕ) : Extends n (fam R) (fam R') := by
  induction n with
  | zero => exact fun V hV => (a'.start V hV).trans (a.start V hV).symm
  | succ n ih =>
    intro V hV
    obtain ⟨hb,hk⟩ := (sp n).part hV
    have e := h.agree_cover h' ih ((sp n).onto V)
    have f := (a'.new n _ hb hk).trans (a.new n _ hb hk).symm
    rw [map_sub,map_sub,e] at f
    exact sub_left_inj.mp f

theorem matches_unique (sp : Splits q)
    (h : Compatible R) (a : Matches q J R) (h' : Compatible R') (a' : Matches q J R') :
    R' = R := by
  have e : R'.ren = R.ren := by
    funext i N
    apply LinearMap.ext
    intro V
    obtain ⟨n,hV⟩ := OneMap.exists_dim V
    exact congrFun (congrFun (Matches.agree sp h a h' a' n V
      (OneMap.dim_mono (Nat.le_succ _) hV)) i) N
  cases R
  cases R'
  rw [Renormalization.mk.injEq]
  exact e

theorem Syzygies.unique (s : Syzygies) (sp : Splits q) (b : Seeds J) :
    ∃! R, Compatible R ∧ OneMap.Covariant R ∧ Matches q J R := by
  obtain ⟨R,h,c,a⟩ := s.realize sp b
  exact ⟨R,⟨h,c,a⟩,fun R' h' => matches_unique sp h a h'.1 h'.2.2⟩

#print axioms TotalJets.Matches
#print axioms TotalJets.Patches
#print axioms TotalJets.Tower.glue
#print axioms TotalJets.Tower.matching
#print axioms TotalJets.Tower.covariant
#print axioms TotalJets.Tower.compatible
#print axioms TotalJets.Syzygies.realize
#print axioms TotalJets.Compatible.agree_cover
#print axioms TotalJets.Matches.agree
#print axioms TotalJets.matches_unique
#print axioms TotalJets.Syzygies.unique

end TotalJets
end
