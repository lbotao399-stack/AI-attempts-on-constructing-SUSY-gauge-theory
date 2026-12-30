import MassLift.Splice
import LatticeDag.Bounds

/-! Joint symmetrization at one weight with distinct null spaces on the two ensembles. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeDag.OneMap
variable {tr : Trajectory} {Z : Submodule ℂ Fam}
open LatticeDag.BoundsSplit

structure Coherence (R : ℕ → Renormalization tr) (Z : Submodule ℂ Fam) : Prop where
  r : ∀ μ, ∀ F ∈ Z, frefl μ F ∈ Z
  p : ∀ F ∈ Z, fpar F ∈ Z
  refl : ∀ n, 6 ≤ n → ∀ μ, ∀ V ∈ Label.dim n,
    fam (R n) (lrefl μ V) - frefl μ (fam (R n) V) ∈ Z
  par : ∀ n, 6 ≤ n → ∀ V ∈ Label.dim n,
    fam (R n) (lpar V) - fpar (fam (R n) V) ∈ Z
  older : ∀ n, 6 ≤ n → ∀ V ∈ Label.dim n, ∃ W ∈ Label.dim n,
    fam (R (n+1)) V - fam (R n) W ∈ Z

structure Glued (R : ℕ → Renormalization tr) (Z : Submodule ℂ Fam)
    (A : Renormalization tr) : Prop where
  cov : Covariant A
  base : ∀ V ∈ Label.dim 6, fam A V - fam (R 6) V ∈ Z
  all : ∀ n, 6 ≤ n → ∀ V ∈ Label.dim n, ∃ W ∈ Label.dim n, fam (R n) V - fam A W ∈ Z
  mem : ∀ V, fam A V ∈ (⨆ n, LinearMap.range (fam (R n))) ⊔ Z

def Shared {t : Trajectory} (A : Renormalization tr) (B : Renormalization t) : Prop :=
  ∀ V ∈ Label.dim 6, fam A V = fam B V

theorem prescribed_base {R : ℕ → Renormalization tr} (r : Coherence R Z)
    {M : Label →ₗ[ℂ] Fam} (hm : Respects tr M)
    (d : ∀ V ∈ Label.dim 6, M V - fam (R 6) V ∈ Z) :
    ∃ A : Renormalization tr, Glued R Z A ∧ ∀ V ∈ Label.dim 6, fam A V = M V := by
  obtain ⟨B,hb,h6,all,mem⟩ := exists_covariant 6 R Z r.r r.p r.refl r.par r.older
  have e (V : Label) (hV : V ∈ Label.dim 6) : M V - fam B V ∈ Z := by
    simpa only [sub_sub_sub_cancel_right] using sub_mem (d V hV) (h6 V hV)
  obtain ⟨A,ha,hm,hd⟩ := splice hb hm e
  refine ⟨A,⟨ha,fun V hV => by rw [hm V hV]; exact d V hV,?_,?_⟩,hm⟩
  · intro n hn V hV
    obtain ⟨W,hW,eq⟩ := all n hn V hV
    exact ⟨W,hW,by simpa only [sub_sub_sub_cancel_right] using sub_mem eq (hd W)⟩
  · intro V
    have hh : fam A V - fam B V ∈ (⨆ n, LinearMap.range (fam (R n))) ⊔ Z :=
      Submodule.mem_sup_right (hd V)
    simpa only [sub_add_cancel] using add_mem hh (mem V)

theorem shared_maps {R : ℕ → Renormalization tr} {W : Submodule ℂ Fam}
    {S : ℕ → Renormalization (massless tr)}
    (r : Coherence R Z) (s : Coherence S W) (h : Shared (R 6) (S 6)) :
    ∃ (A : Renormalization tr) (B : Renormalization (massless tr)),
      Glued R Z A ∧ Glued S W B ∧ Shared A B := by
  obtain ⟨M,⟨good,hm⟩,mr,mp⟩ := exists_sym 6 (R 6) (Z ⊓ W)
    (fun μ F hF => ⟨r.r μ F hF.1,s.r μ F hF.2⟩)
    (fun F hF => ⟨r.p F hF.1,s.p F hF.2⟩)
    (fun μ V hV => ⟨r.refl 6 le_rfl μ V hV,by
      rw [h _ (lrefl_dim μ hV),h V hV]; exact s.refl 6 le_rfl μ V hV⟩)
    (fun V hV => ⟨r.par 6 le_rfl V hV,by
      rw [h _ (lpar_dim hV),h V hV]; exact s.par 6 le_rfl V hV⟩)
  have hg : Respects tr M := ⟨good,mr,mp⟩
  have hg' : Respects (massless tr) M := ⟨good,mr,mp⟩
  obtain ⟨A,ha,ea⟩ := prescribed_base r hg fun V hV => (hm V hV).1
  obtain ⟨B,hb,eb⟩ := prescribed_base s hg' fun V hV => by
    rw [← h V hV]
    exact (hm V hV).2
  exact ⟨A,B,ha,hb,fun V hV => (ea V hV).trans (eb V hV).symm⟩

#print axioms MassLift.Coherence
#print axioms MassLift.Glued
#print axioms MassLift.Shared
#print axioms MassLift.prescribed_base
#print axioms MassLift.shared_maps

end MassLift
end
