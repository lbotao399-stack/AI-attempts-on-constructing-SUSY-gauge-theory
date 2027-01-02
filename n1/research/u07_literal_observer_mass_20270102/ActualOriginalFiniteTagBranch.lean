import n1.research.u07_literal_observer_mass_20270102.ActualOldNativeRawTagWeightCore432
import XuGap.ActualFiniteSU2OverlapU01

/-! Exact finite numerical original site/bond branch law on a fixed
actual moving Config and physical shared tag tuple. Predicates are
parameters so the identical original rawSiteOK/rawSiteEligible/rawBondOK
can be inserted without duplicating those declarations. No outer law
or selected history existence is supplied. -/
namespace U07ActualTagBranch
open XuGap XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
open Finset
noncomputable section
variable {n m : ℕ}
variable {S A B Box : Type*} [Fintype A] [Nonempty A]
  [Fintype B] [Nonempty B] [Fintype Box] [Nonempty Box]

def siteBranch (ok : S→Config n→Site m→Prop)
    (eligible : S→Config n→Site m→A→Prop)
    (x : S) (U : Config n) (p : Site m) (a : A) : ℝ := by
  classical
  exact if ok x U p then actualOldUniformReference432 A a
    else if eligible x U p a then ((Finset.univ.filter (eligible x U p)).card:ℝ)⁻¹ else 0

omit [Nonempty A] in
theorem siteBranch_nonneg (ok : S→Config n→Site m→Prop)
    (eligible : S→Config n→Site m→A→Prop)
    (x : S) (U : Config n) (p : Site m) (a : A) :
    0≤siteBranch ok eligible x U p a := by
  classical
  unfold siteBranch
  split
  · exact actualOldUniformReferenceNonneg432 A a
  · split
    · positivity
    · exact le_rfl

theorem siteBranch_unit (ok : S→Config n→Site m→Prop)
    (eligible : S→Config n→Site m→A→Prop)
    (x : S) (U : Config n) (p : Site m)
    (hne : ¬ok x U p→∃a,eligible x U p a) :
    ∑ a:A,siteBranch ok eligible x U p a = 1 := by
  classical
  by_cases h : ok x U p
  · simp [siteBranch,h,actualOldUniformReferenceUnit432]
  · obtain ⟨a,ha⟩ := hne h
    let F : Finset A := Finset.univ.filter (eligible x U p)
    have hF : F.Nonempty := ⟨a,by simp [F,ha]⟩
    have hc : (F.card:ℝ) ≠ 0 := by
      exact_mod_cast Finset.card_ne_zero.mpr hF
    calc
      _ = ∑ a∈F, (F.card:ℝ)⁻¹ := by
        simp only [siteBranch,h,if_false,F]
        rw [Finset.sum_filter]
      _ = (F.card:ℝ)*(F.card:ℝ)⁻¹ := by
        simp [nsmul_eq_mul]
      _ = 1 := mul_inv_cancel₀ hc

def bondBranch (JN : ℕ) (ok : S→Config n→(Site m→A)→Link m→Prop)
    (decode : Link m→(Fin JN→Box)→B)
    (x : S) (U : Config n) (a : Site m→A) (e : Link m) (b : B) : ℝ := by
  classical
  exact if ok x U a e then actualOldUniformReference432 B b
    else actualOldBoxPushWeight432 (decode e) b

omit [Fintype A] [Nonempty A] [Nonempty B] [Nonempty Box] in
theorem bondBranch_nonneg (JN : ℕ) (ok : S→Config n→(Site m→A)→Link m→Prop)
    (decode : Link m→(Fin JN→Box)→B) (x : S) (U : Config n)
    (a : Site m→A) (e : Link m) (b : B) :
    0≤bondBranch JN ok decode x U a e b := by
  classical
  unfold bondBranch
  split
  · exact actualOldUniformReferenceNonneg432 B b
  · exact actualOldBoxPushWeightNonneg432 _ _

omit [Fintype A] [Nonempty A] in
theorem bondBranch_unit (JN : ℕ) (ok : S→Config n→(Site m→A)→Link m→Prop)
    (decode : Link m→(Fin JN→Box)→B) (x : S) (U : Config n)
    (a : Site m→A) (e : Link m) :
    ∑ b:B,bondBranch JN ok decode x U a e b = 1 := by
  classical
  by_cases h : ok x U a e
  · simp [bondBranch,h,actualOldUniformReferenceUnit432]
  · simp [bondBranch,h,actualOldBoxPushWeightUnit432]

def siteRelative (ok : S→Config n→Site m→Prop)
    (eligible : S→Config n→Site m→A→Prop)
    (x : S) (U : Config n) (p : Site m) (a : A) : ℝ :=
    (Fintype.card A:ℝ)*siteBranch ok eligible x U p a

def bondRelative (JN : ℕ) (ok : S→Config n→(Site m→A)→Link m→Prop)
    (decode : Link m→(Fin JN→Box)→B)
    (x : S) (U : Config n) (a : Site m→A) (e : Link m) (b : B) : ℝ :=
    (Fintype.card B:ℝ)*bondBranch JN ok decode x U a e b

theorem siteRelative_exact (ok : S→Config n→Site m→Prop)
    (eligible : S→Config n→Site m→A→Prop)
    (x : S) (U : Config n) (p : Site m) (a : A) :
    actualOldUniformReference432 A a*siteRelative ok eligible x U p a =
      siteBranch ok eligible x U p a := by
  unfold actualOldUniformReference432 siteRelative
  have hc : (Fintype.card A:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [←mul_assoc,inv_mul_cancel₀ hc,one_mul]

omit [Fintype A] [Nonempty A] [Nonempty Box] in
theorem bondRelative_exact (JN : ℕ) (ok : S→Config n→(Site m→A)→Link m→Prop)
    (decode : Link m→(Fin JN→Box)→B) (x : S) (U : Config n)
    (a : Site m→A) (e : Link m) (b : B) :
    actualOldUniformReference432 B b*bondRelative JN ok decode x U a e b =
      bondBranch JN ok decode x U a e b := by
  unfold actualOldUniformReference432 bondRelative
  have hc : (Fintype.card B:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [←mul_assoc,inv_mul_cancel₀ hc,one_mul]

theorem siteRelative_bound (ok : S→Config n→Site m→Prop)
    (eligible : S→Config n→Site m→A→Prop)
    (x : S) (U : Config n) (p : Site m) (a : A)
    (hne : ¬ok x U p→∃i,eligible x U p i) :
    0≤siteRelative ok eligible x U p a ∧ siteRelative ok eligible x U p a≤Fintype.card A := by
  have hp := siteBranch_nonneg ok eligible x U p
  have hu := siteBranch_unit ok eligible x U p hne
  have hle : siteBranch ok eligible x U p a≤1 := by
    rw [←hu]
    exact Finset.single_le_sum (fun i _=>hp i) (Finset.mem_univ a)
  unfold siteRelative
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (hp a),by
    simpa using mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (Fintype.card A) : (0:ℝ)≤_)⟩

omit [Fintype A] [Nonempty A] in
theorem bondRelative_bound (JN : ℕ) (ok : S→Config n→(Site m→A)→Link m→Prop)
    (decode : Link m→(Fin JN→Box)→B) (x : S) (U : Config n)
    (a : Site m→A) (e : Link m) (b : B) :
    0≤bondRelative JN ok decode x U a e b ∧ bondRelative JN ok decode x U a e b≤Fintype.card B := by
  have hp := bondBranch_nonneg JN ok decode x U a e
  have hu := bondBranch_unit JN ok decode x U a e
  have hle : bondBranch JN ok decode x U a e b≤1 := by
    rw [←hu]
    exact Finset.single_le_sum (fun i _=>hp i) (Finset.mem_univ b)
  unfold bondRelative
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (hp b),by
    simpa using mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (Fintype.card B) : (0:ℝ)≤_)⟩

omit [Nonempty A] in
theorem failed_site_relative_live (ok : S→Config n→Site m→Prop)
    (eligible : S→Config n→Site m→A→Prop)
    (x : S) (U : Config n) (p : Site m) (a : A)
    (hf : ¬ok x U p) (hl : siteRelative ok eligible x U p a≠0) :
    eligible x U p a := by
  classical
  by_contra he
  apply hl
  simp [siteRelative,siteBranch,hf,he]

theorem box_push_positive_iff {D T:Type*}[Fintype D][Nonempty D][Fintype T]
    (decode:D→T)(b:T):
    0<actualOldBoxPushWeight432 decode b ↔ ∃d:D,decode d=b := by
  classical
  constructor
  · intro h
    by_contra hn
    have hn':∀d:D,decode d≠b:=fun d hd=>hn ⟨d,hd⟩
    unfold actualOldBoxPushWeight432 at h
    simp [hn'] at h
  · rintro ⟨d,hd⟩
    unfold actualOldBoxPushWeight432
    have hle:(if decode d=b then actualOldUniformReference432 D d else 0)≤
        ∑ e:D,if decode e=b then actualOldUniformReference432 D e else 0 := by
      exact Finset.single_le_sum (f:=fun e:D=>if decode e=b then actualOldUniformReference432 D e else 0) (fun e _=>by
        split
        · exact actualOldUniformReferenceNonneg432 D e
        · exact le_rfl) (Finset.mem_univ d)
    have h : 0<actualOldUniformReference432 D d := by
      unfold actualOldUniformReference432
      positivity
    rw [if_pos hd] at hle
    exact h.trans_le hle

omit [Fintype A] [Nonempty A] in
theorem failed_bond_relative_live (JN:ℕ)
    (ok:S→Config n→(Site m→A)→Link m→Prop)(decode:Link m→(Fin JN→Box)→B)
    (x:S)(U:Config n)(a:Site m→A)(e:Link m)(b:B)
    (hf:¬ok x U a e)(hl:bondRelative JN ok decode x U a e b≠0):
    ∃d:Fin JN→Box,decode e d=b := by
  classical
  have hp:0≤bondRelative JN ok decode x U a e b :=
    (bondRelative_bound JN ok decode x U a e b).1
  have hpos : 0<bondRelative JN ok decode x U a e b := lt_of_le_of_ne hp (Ne.symm hl)
  unfold bondRelative bondBranch at hpos
  rw [if_neg hf] at hpos
  exact (box_push_positive_iff (decode e) b).mp (pos_of_mul_pos_right hpos (Nat.cast_nonneg (Fintype.card B)))

#print axioms box_push_positive_iff
#print axioms failed_bond_relative_live
#print axioms siteBranch_unit
#print axioms bondBranch_unit
#print axioms siteRelative_exact
#print axioms bondRelative_exact
#print axioms siteRelative_bound
#print axioms bondRelative_bound
#print axioms failed_site_relative_live
end
end U07ActualTagBranch
