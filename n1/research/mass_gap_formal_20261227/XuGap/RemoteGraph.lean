import XuGap.DenseShift

/-!
# Lifting commutation on the smooth domain to the remote algebra

The resolvent and its adjoint reduce **every** remote graph at once.
Direct approximation at the energy order of a single field is used at
a smaller parameter that is free to depend on that field.
-/
noncomputable section
open ContinuousLinearMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {D : Submodule ℂ H} {N T : Module.End ℂ D}
  {M : Set (CoreField D)} {B R : H →L[ℂ] H} {t : ℝ}

theorem RegularCuts.remote (p : RegularCuts N) (d : Dense (D : Set H))
    (a : TimeRegular N T) (ht : T.IsSymmetric) (h : CoreResolvent T t R)
    (F : CoreField D) (hc : Commute T F.act) (hb : F.Polynomial N) :
    (F.closure d).Stable R R := by
  obtain ⟨m,c,_,eb⟩ := hb
  obtain ⟨δ,hδ,hap⟩ := p.approximates a ht m
  let u := min 1 (δ / (1+|t|))
  have hp : 0 < u := lt_min zero_lt_one (by positivity)
  have h₁ : u ≤ 1 := min_le_left _ _
  have hu : |u*t| ≤ δ := by
    rw [abs_mul,abs_of_pos hp]
    have hh : u ≤ δ / (1+|t|) := min_le_right _ _
    rw [le_div_iff₀ (by positivity : 0 < 1+|t|)] at hh
    nlinarith only [hh,hp]
  obtain ⟨S,hs⟩ := CoreResolvent.exists_of_dense ht ((hap _ hu).dense d p.increasing)
  exact h.transfer hs rfl hp h₁ _ (hs.stable_of_approx d p.increasing F hc eb (hap _ hu))

theorem RegularCuts.in_commutant (p : RegularCuts N) (d : Dense (D : Set H))
    (a : TimeRegular N T) (ht : T.IsSymmetric)
    (hc : ∀ F ∈ M, Commute T F.act) (hb : ∀ F ∈ M, F.Polynomial N) :
    ∃ t : ℝ, 0 < t ∧ ∃ R, CoreResolvent T t R ∧ GraphComm d M R := by
  obtain ⟨t,hp,hap⟩ := p.approximates a ht 0
  have h₁ : |t| ≤ t := (abs_of_pos hp).le
  have h₂ : |-t| ≤ t := by rwa [abs_neg]
  obtain ⟨R,hr⟩ := CoreResolvent.exists_of_dense ht ((hap _ h₁).dense d p.increasing)
  obtain ⟨S,hs⟩ := CoreResolvent.exists_of_dense ht ((hap _ h₂).dense d p.increasing)
  refine ⟨t,hp,R,hr,fun F hf => ?_⟩
  rw [hr.adjoint ht hs]
  exact ⟨p.remote d a ht hr F (hc _ hf) (hb _ hf),p.remote d a ht hs F (hc _ hf) (hb _ hf)⟩

theorem RegularCuts.observed (p : RegularCuts N) (d : Dense (D : Set H))
    (a : TimeRegular N T) (ht : T.IsSymmetric)
    (hc : ∀ F ∈ M, Commute T F.act) (hb : ∀ F ∈ M, F.Polynomial N)
    (hB : Observed d M B) (b : Module.End ℂ D) (he : ∀ x : D, B x = b x) :
    Commute T b := by
  obtain ⟨t,hp,R,hr,hg⟩ := p.in_commutant d a ht hc hb
  exact LinearMap.ext (hr.intertwine d ht hp.ne' b he (hB R hg))

#print axioms XuGap.RegularCuts.remote
#print axioms XuGap.RegularCuts.in_commutant
#print axioms XuGap.RegularCuts.observed

end XuGap
