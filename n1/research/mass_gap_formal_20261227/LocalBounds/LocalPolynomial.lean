import LocalBounds.Affiliated
import LocalBounds.Variation

/-!
# Homogeneous local polynomials as the generating family in D.2

A polynomial built from compact generators in an open diamond has a
strict margin inside it. Its graph is therefore reduced by the
commutant of the original bounded algebra, and adjoining these fields
does not enlarge that algebra. The supersymmetry Ward law needs to
give a local polynomial only for elementary compact smears.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
open Compose
open Continuum (Motion Generators Fields Charges Tests Ops space)

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000

local notation "Op" H:max => H →L[ℂ] H
local notation "adj" => ContinuousLinearMap.adjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Motion s} {g : Generators m}
    {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    (F : Fields m t Λ) (q : Charges g F.grade)
    {A : Ops D} {O : Set Spacetime} {L : Op H} {x : Spacetime} {r R : ℝ}

private theorem shrink_compact {K : Set Spacetime} (h : IsCompact K)
    (hk : K ⊆ diamond x R) : ∃ r < R, K ⊆ diamond x r := by
  rcases K.eq_empty_or_nonempty with h₀|hn
  · exact ⟨R-1,by linarith,by simp [h₀]⟩
  let cost (y : Spacetime) := |y 0 - x 0| + ‖space y - space x‖
  have cont : Continuous cost := by unfold cost; fun_prop
  obtain ⟨y,hy,maximal⟩ := h.exists_isMaxOn hn cont.continuousOn
  obtain ⟨r,hr,hR⟩ := exists_between (show cost y < R from hk hy)
  exact ⟨r,hR,fun _ hz => (maximal hz).trans_lt hr⟩

private theorem poly_increase (h : r ≤ R) :
    localPoly F (diamond x r) ≤ localPoly F (diamond x R) := by
  apply Algebra.adjoin_mono
  rintro _ ⟨a,f,hf,rfl⟩
  exact ⟨a,f,fun y hy => lt_of_lt_of_le (hf hy) h,rfl⟩

theorem Compose.polynomial_room (h : A ∈ localPoly F (diamond x R)) :
    ∃ r < R, A ∈ localPoly F (diamond x r) := by
  unfold localPoly at h
  induction h using Algebra.adjoin_induction with
  | mem Y hy =>
    obtain ⟨a,f,hf,rfl⟩ := hy
    obtain ⟨r,hr,sub⟩ := shrink_compact f.property hf
    exact ⟨r,hr,Algebra.subset_adjoin ⟨a,f,sub,rfl⟩⟩
  | algebraMap z => exact ⟨R-1,by linarith,(localPoly F _).algebraMap_mem z⟩
  | add a b _ _ ih jh =>
    obtain ⟨u,hu,ha⟩ := ih
    obtain ⟨v,hv,hb⟩ := jh
    exact ⟨max u v,max_lt hu hv,(localPoly F _).add_mem
      (poly_increase F (le_max_left u v) ha) (poly_increase F (le_max_right u v) hb)⟩
  | mul a b _ _ ih jh =>
    obtain ⟨u,hu,ha⟩ := ih
    obtain ⟨v,hv,hb⟩ := jh
    exact ⟨max u v,max_lt hu hv,(localPoly F _).mul_mem
      (poly_increase F (le_max_left u v) ha) (poly_increase F (le_max_right u v) hb)⟩

def Compose.domainPoly (O : Set Spacetime) : Subalgebra ℂ (Module.End ℂ D) :=
  Algebra.adjoin ℂ (Ops.act '' F.generators O)

theorem Compose.domain_poly_iff {T : Module.End ℂ D} :
    T ∈ domainPoly F O ↔ ∃ A ∈ localPoly F O, A.act = T := by
  let f : Ops D →ₐ[ℂ] Module.End ℂ D := (Continuum.algebra D).val
  have h : domainPoly F O = (localPoly F O).map f := (f.map_adjoin _).symm
  rw [h]
  exact Subalgebra.mem_map

def Compose.gradedPoly (O : Set Spacetime) : Set (Module.End ℂ D) :=
  {T | T ∈ domainPoly F O ∧ ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ T * F.grade.core = σ • (F.grade.core * T)}

theorem Compose.grade_generators :
    Ops.act '' F.generators O ⊆ gradedPoly F O := by
  rintro _ ⟨A,hA,rfl⟩
  refine ⟨Algebra.subset_adjoin ⟨A,hA,rfl⟩,?_⟩
  obtain ⟨a,f,_,rfl⟩ := hA
  refine ⟨Continuum.sign (F.parity a),by cases F.parity a <;> simp [Continuum.sign],?_⟩
  change F.smear a f * F.grade.core = _ • (F.grade.core * F.smear a f)
  rw [F.homogeneous,smul_smul]
  cases F.parity a <;> simp [Continuum.sign]

include q in
theorem Compose.polynomial_reduction {T : Module.End ℂ D}
    (ht : T ∈ domainPoly F (diamond x R))
    (comm : ∀ B ∈ F.bounded (diamond x R), Commute L B) :
    D3.Preserves T L ∧ D3.Preserves T (adj L) := by
  obtain ⟨A,ha,rfl⟩ := (domain_poly_iff F).mp ht
  obtain ⟨r,hr,h⟩ := polynomial_room F ha
  exact polynomial_graph F q hr h comm

include q in
theorem Compose.poly_generated (x : Spacetime) (R : ℝ) (B : Op H) :
    B ∈ F.bounded (diamond x R) ↔ D3.Generated (gradedPoly F (diamond x R)) B := by
  constructor
  · intro hb L hl
    exact (bounded_generated F _ B).mp hb L (fun Y hy => hl Y (grade_generators F hy))
  · intro h
    apply Fields.mem_bounded.mpr
    intro L hl
    exact h L (fun _ ha => polynomial_reduction F q ha.1 (Fields.commutant.mp hl))

def Compose.local_variation : Prop :=
  ∀ x r, 0 < r → ∀ a (f : t.compact), tsupport (t.val f) ⊆ diamond x r →
    ∀ z w, D3.realCharge q.physical z w * F.smear a f -
      Continuum.sign (F.parity a) • (F.smear a f * D3.realCharge q.physical z w)
      ∈ domainPoly F (diamond x r)

theorem Compose.variation_of_single (h : super_local F q) : local_variation F q :=
  fun x r hr a f hf z w => Algebra.subset_adjoin (h x r hr a f hf z w)

theorem Compose.variation_local (h : local_variation F q) (hr : 0 < R)
    {T : Module.End ℂ D} (ht : T ∈ gradedPoly F (diamond x R)) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ T * F.grade.core = σ • (F.grade.core * T) ∧
      ∀ z w, D3.realCharge q.physical z w * T - σ • (T * D3.realCharge q.physical z w)
        ∈ gradedPoly F (diamond x R) := by
  obtain ⟨hm,σ,hs,hg⟩ := ht
  refine ⟨σ,hs,hg,?_⟩
  intro z w
  have hu := charge_units q
  have square := hu.parity.inv
  have twisted : F.grade.core * T * F.grade.core = σ • T := by
    rw [mul_assoc,hg,mul_smul_comm,← mul_assoc,square,one_mul]
  refine ⟨?_, -σ,by rcases hs with rfl|rfl <;> simp,graded_derivative (hu.odd z w) hg⟩
  rw [← smul_mul_assoc,← twisted]
  refine (twisted_closure square (Ops.act '' F.generators (diamond x R)) ?_ hm).2
  rintro _ ⟨A,hA,rfl⟩
  have e : A.act ∈ domainPoly F (diamond x R) := Algebra.subset_adjoin ⟨A,hA,rfl⟩
  obtain ⟨a,f,hf,rfl⟩ := hA
  have u : F.grade.core * (F.generator a f).act * F.grade.core =
      Continuum.sign (F.parity a) • (F.generator a f).act := by
    change F.grade.core * F.smear a f * F.grade.core = _ • F.smear a f
    rw [F.homogeneous,smul_mul_assoc,mul_assoc,square,mul_one]
  rw [u,smul_mul_assoc]
  exact ⟨(domainPoly F _).smul_mem e _,h x R hr a f hf z w⟩

#print axioms XuGap.Compose.polynomial_room
#print axioms XuGap.Compose.domain_poly_iff
#print axioms XuGap.Compose.grade_generators
#print axioms XuGap.Compose.polynomial_reduction
#print axioms XuGap.Compose.poly_generated
#print axioms XuGap.Compose.variation_of_single
#print axioms XuGap.Compose.variation_local
end XuGap
