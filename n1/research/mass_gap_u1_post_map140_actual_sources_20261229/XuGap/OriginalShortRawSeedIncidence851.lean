import XuGap.OriginalShortRawCoverage851
namespace XuGap.NativeSchwartz
variable {X P K:Type}[DecidableEq X]
/- Literal original partition (10.10) and (11.1): a recorded actual
fine flag has an incident fine plaquette above t, while a selected
default has chord at most 2δ_fine t<t. Hence its original K flag must
have an actual selected nondefault plaquette. Must apply before
other defaults are expanded; afterwards keep this incidence. -/
omit [DecidableEq X] in
theorem originalShortRawSeedIncidence851
    (incident:X→Finset P)(chord:P→ℝ)(t δ:ℝ)(ht:0<t)(hδ:2*δ<1)
    (bad:Finset X)(nondefault:Finset P)
    (hBad:∀ x∈bad,∃ p∈incident x,t<chord p)
    (hDefault:∀ p,p∉nondefault→chord p≤2*δ*t):
    ∀ x∈bad,∃ p∈incident x,p∈nondefault:=by
  intro x hx
  obtain ⟨p,hp,hc⟩:=hBad x hx
  refine ⟨p,hp,?_⟩
  by_contra h
  have hd:=hDefault p h
  have hh:=mul_lt_mul_of_pos_right hδ ht
  linarith
/-- Same selected K assignments as the exact raw source coverage
product. No K occurrence is assigned to a new seed if a required
old incidence is not present. -/
theorem originalShortAssignedSeedIncidence851
    (selected:Finset K)(support:K→Finset X)(assigned:K→Finset X)
    (bad:Finset X)(incident:X→Finset P)(nondefault:Finset P)
    (h:originalShortRawCoverage851 selected support bad assigned)
    (hinc:∀ x∈bad,∃ p∈incident x,p∈nondefault):
    ∀ k∈selected,∀ x∈assigned k,∃ p∈incident x,p∈nondefault:=by
  intro k hk x hx
  apply hinc x
  rw [h.2 k hk] at hx
  exact (Finset.mem_inter.mp hx).1
#print axioms originalShortRawSeedIncidence851
#print axioms originalShortAssignedSeedIncidence851
end XuGap.NativeSchwartz
