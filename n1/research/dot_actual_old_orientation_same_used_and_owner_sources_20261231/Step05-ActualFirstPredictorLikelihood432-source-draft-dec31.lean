import ActualLemma11ReferenceComponentArrays432

/-! Original primary §11.1 likelihood relative to uniform
pre-eligibility finite physical frame/bond tag. Same chosen actual
branch/eligible roster and probability; zero branch remains value.
No derivative through eligibility. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {T:Type}[Fintype T][DecidableEq T]

def actualFirstFrameLikelihood432 (minimizing:Bool)(avail:Finset T)(tag:T):ℝ:=
  if minimizing then 1
  else if tag∈avail then (Fintype.card T:ℝ)/(avail.card:ℝ) else 0

theorem actualFirstFrameLikelihoodCap432 (minimizing:Bool)(avail:Finset T)(tag:T)
    (ha:avail.Nonempty):
    0≤actualFirstFrameLikelihood432 minimizing avail tag ∧
      actualFirstFrameLikelihood432 minimizing avail tag≤max 1 (Fintype.card T:ℝ):=by
  have hc:1≤(avail.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr ha
  have hT:0≤(Fintype.card T:ℝ):=by positivity
  unfold actualFirstFrameLikelihood432
  split
  · exact ⟨by norm_num,le_max_left _ _⟩
  · split
    · constructor
      · positivity
      · refine le_trans ?_ (le_max_right _ _)
        apply (div_le_iff₀ (by positivity:0<(avail.card:ℝ))).2
        nlinarith [mul_le_mul_of_nonneg_left hc hT]
    · exact ⟨le_rfl,le_trans zero_le_one (le_max_left _ _)⟩

theorem actualFirstFrameLikelihoodNormalized432 [Nonempty T] (minimizing:Bool)
    (avail:Finset T)(ha:avail.Nonempty):
    (Fintype.card T:ℝ)⁻¹*(∑tag:T,actualFirstFrameLikelihood432 minimizing avail tag)=1:=by
  classical
  have hT:(Fintype.card T:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  have hA:(avail.card:ℝ)≠0:=by exact_mod_cast (Finset.card_pos.mpr ha).ne'
  cases minimizing
  · unfold actualFirstFrameLikelihood432
    simp only [Bool.false_eq_true,ite_false]
    rw [←Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
    field_simp
  · unfold actualFirstFrameLikelihood432
    simp [hT]

def actualFirstBondLikelihood432 (minimizing:Bool)(prob:T→ℝ)(tag:T):ℝ:=
  if minimizing then 1 else (Fintype.card T:ℝ)*prob tag

theorem actualFirstBondLikelihoodCap432 (minimizing:Bool)(prob:T→ℝ)
    (hp:∀t,0≤prob t)(hs:∑t,prob t=1)(tag:T):
    0≤actualFirstBondLikelihood432 minimizing prob tag ∧
      actualFirstBondLikelihood432 minimizing prob tag≤max 1 (Fintype.card T:ℝ):=by
  have htag:prob tag≤1:=by
    rw [←hs]
    exact Finset.single_le_sum (fun t _=>hp t) (Finset.mem_univ tag)
  unfold actualFirstBondLikelihood432
  split
  · exact ⟨zero_le_one,le_max_left _ _⟩
  · refine ⟨by positivity,le_trans ?_ (le_max_right _ _)⟩
    simpa using mul_le_mul_of_nonneg_left htag (by positivity:(0:ℝ)≤Fintype.card T)

theorem actualFirstBondLikelihoodNormalized432 [Nonempty T] (minimizing:Bool)
    (prob:T→ℝ)(hs:∑t,prob t=1):
    (Fintype.card T:ℝ)⁻¹*(∑tag:T,actualFirstBondLikelihood432 minimizing prob tag)=1:=by
  have hT:(Fintype.card T:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  cases minimizing
  · unfold actualFirstBondLikelihood432
    simp only [Bool.false_eq_true,ite_false,←Finset.mul_sum,hs,mul_one]
    exact inv_mul_cancel₀ hT
  · unfold actualFirstBondLikelihood432
    simp [hT]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstFrameLikelihoodNormalized432
#print axioms Step17Source.Occupied.HardTwo.actualFirstBondLikelihoodNormalized432
