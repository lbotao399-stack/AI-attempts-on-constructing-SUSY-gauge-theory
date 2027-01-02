import YM.CF.Prism.Gale
import YM.CF.Urn.Haven
import YM.CF.Haro.Cargo

/-! Candidate first same-tag primitive for the full even source.
    Literal original portB, put, Flour, gauge and soar are used;
    neither mixed tray_in nor a missing same-type Neutral hypothesis
    is invoked. Native dependency closure is not yet installed. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Prism.SameTag
open Matrix Finset Fock Pastry Scree Tulip Urn Hake Proa Cube Skye SU
open scoped Matrix.Norms.L2Operator BigOperators
attribute [local instance] opCStarAlgebra

section Ordered
variable {κ : Type*} [LinearOrder κ] [Fintype κ]

lemma port_self (F : FC κ) (i : κ) : portB F i i = 0 := by
  rw [port_eq,if_pos rfl]

lemma port_linear (z : ℂ) (F : FC κ) (i j : κ) :
    portB (z • F) i j = z * portB F i j := by
  by_cases h:i=j
  · simp [port_eq,h]
  rw [port_eq,port_eq,if_neg h,if_neg h,crumb_scale]
  ring

lemma port_finsum {ι : Type*} (S : Finset ι) (F : ι → FC κ) (i j : κ) :
    portB (∑ k∈S,F k) i j = ∑ k∈S,portB (F k) i j := by
  by_cases h:i=j
  · simp [port_eq,h]
  simp_rw [port_eq,if_neg h,crumb_sum,mul_sum]

/-- Literal equal or reversed exterior pair, with independent repeated-slot zero. -/
lemma port_put_pair (p q i j : κ) :
    portB (put p * put q) i j =
      if p=q ∨ i=j then 0 else
      if i=p ∧ j=q then 1 else
      if i=q ∧ j=p then -1 else 0 := by
  by_cases hpq:p=q
  · subst q
    simp [put_sq,port_eq]
  by_cases hij:i=j
  · subst j
    simp [port_eq]
  have htag : poke ({p,q}:Finset κ) = parity p {q} • (put p * put q) := by
    unfold poke
    rw [Poly.tag_any (cane κ) {q} p (by simpa using hpq),Poly.tag_once]
    rfl
  have hw : put p * put q = parity p {q} • poke ({p,q}:Finset κ) := by
    rw [htag,smul_smul,parity_sq,one_smul]
  rw [hw,port_linear,port_eq,if_neg hij,chip]
  simp only [hpq,hij,or_self,if_false]
  by_cases ha : i=p ∧ j=q
  · obtain ⟨rfl,rfl⟩ := ha
    simp [parity_sq,mul_assoc]
  by_cases hb : i=q ∧ j=p
  · obtain ⟨rfl,rfl⟩ := hb
    have hset : ({q,p}:Finset κ)={p,q} := by ext x; simp [or_comm]
    have hsign : parity p {q} * parity q {p} = -1 := by
      rcases lt_or_gt_of_ne hpq with h|h
      · simp [parity,h,not_lt.mpr h.le]
      · simp [parity,h,not_lt.mpr h.le]
    rw [hset,if_pos rfl,mul_one,hsign]
    simp [hpq,hpq.symm]
  have hset : ({i,j}:Finset κ) ≠ {p,q} := by
    intro e
    have hi : i=p ∨ i=q := by
      have h : i∈({p,q}:Finset κ) := e ▸ (show i∈({i,j}:Finset κ) from by simp)
      simpa using h
    have hj : j=p ∨ j=q := by
      have h : j∈({p,q}:Finset κ) := e ▸ (show j∈({i,j}:Finset κ) from by simp)
      simpa using h
    rcases hi with rfl|rfl <;> rcases hj with hj|hj
    · exact hij hj.symm
    · exact ha ⟨rfl,hj⟩
    · exact hb ⟨rfl,hj⟩
    · exact hij hj.symm
  simp [hset,ha,hb]

lemma pair_reverse (F : FC κ) (i j : κ) :
    portB F j i = -portB F i j := by
  by_cases h:i=j
  · subst j
    simp [port_eq]
  have hset : ({j,i}:Finset κ) = {i,j} := by ext x; simp [or_comm]
  rw [port_eq,port_eq,if_neg h.symm,if_neg h,hset]
  rcases lt_or_gt_of_ne h with hp|hp
  · simp [parity,hp,not_lt.mpr hp.le]
  · simp [parity,hp,not_lt.mpr hp.le]

end Ordered

section SameTag
variable {n : Side}

/-- Half of the complete ordered same-tag sum. A labeled matrix need not be
skew; the exterior polynomial takes its actual antisymmetrization. -/
def quadratic (b : Bool) (K : Op (Single n)) : FC (Dwell n) :=
  ∑ i : Single n, ∑ j : Single n,
    ((1/2:ℂ)*K i j) • (put (b,i) * put (b,j))

lemma quadratic_port (b : Bool) (K : Op (Single n)) (i j : Single n) :
    portB (quadratic b K) (b,i) (b,j) =
      (1/2:ℂ)*(K i j-K j i) := by
  by_cases h:i=j
  · subst j
    simp [port_self]
  unfold quadratic
  simp_rw [port_finsum,port_linear,port_put_pair]
  have hsum (p q : Single n) :
      ((1/2:ℂ)*K p q) *
        (if (b,p)=(b,q) ∨ (b,i)=(b,j) then 0
         else if (b,i)=(b,p) ∧ (b,j)=(b,q) then 1
         else if (b,i)=(b,q) ∧ (b,j)=(b,p) then -1 else 0)
      = (if p=i ∧ q=j then (1/2:ℂ)*K i j else 0) -
        (if p=j ∧ q=i then (1/2:ℂ)*K j i else 0) := by
    by_cases hp:p=q
    · subst q
      simp only [Prod.mk.injEq,true_and,or_true,if_true,mul_zero]
      by_cases hi:p=i <;> by_cases hj:p=j <;> simp_all
    by_cases hp1:p=i <;> by_cases hp2:p=j <;>
      by_cases hq1:q=i <;> by_cases hq2:q=j <;> simp_all
  simp_rw [hsum,Finset.sum_sub_distrib]
  have hhit (p q : Single n) (z : ℂ) :
      (∑ x : Single n, ∑ y : Single n, if x=p ∧ y=q then z else 0) = z := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [hhit i j,hhit j i]
  ring

lemma quadratic_skew_recovery (b : Bool) (K : Op (Single n))
    (hK : Kᵀ = -K) (i j : Single n) :
    portB (quadratic b K) (b,i) (b,j) = K i j := by
  rw [quadratic_port]
  have ht : K j i = -K i j := congrFun (congrFun hK i) j
  rw [ht]
  ring

lemma quadratic_fitted (b : Bool) (K : Op (Single n)) (S : Finset (Dwell n))
    (hK : ∀ i j, K i j ≠ 0 → (b,i)∈S ∧ (b,j)∈S) :
    Flour S (quadratic b K) := by
  classical
  unfold quadratic
  apply Flour.sum
  intro i _
  apply Flour.sum
  intro j _
  by_cases hz : K i j=0
  · rw [hz,mul_zero,zero_smul]
    exact Flour.trivial
  by_cases he:i=j
  · subst j
    rw [put_sq,smul_zero]
    exact Flour.trivial
  let a : Dwell n := (b,i)
  let c : Dwell n := (b,j)
  have hac:a≠c := by
    intro h
    exact he (congrArg Prod.snd h)
  have ht : ({a,c}:Finset (Dwell n)) ∈ Wheat S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,?_⟩
    · intro x hx
      rcases (show x=a ∨ x=c from by simpa using hx) with rfl|rfl
      · exact (hK i j hz).1
      · exact (hK i j hz).2
    rw [Finset.card_pair hac]
    exact (by decide)
  have htag : poke ({a,c}:Finset (Dwell n)) =
      parity a {c} • (put a * put c) := by
    unfold poke
    rw [Poly.tag_any (cane (Dwell n)) {c} a (by simpa using hac),Poly.tag_once]
    rfl
  have hp : put a * put c = parity a {c} • poke ({a,c}:Finset (Dwell n)) := by
    rw [htag,smul_smul,parity_sq,one_smul]
  change Flour S (((1/2:ℂ)*K i j) • (put a * put c))
  rw [hp]
  exact ((Flour.point ht).smul _).smul _

def quadraticCipher (b : Bool) (K : Op (Single n)) : Cipher n :=
  ⟨quadratic b K,quadratic_fitted b K univ (fun _ _ _=>⟨mem_univ _,mem_univ _⟩)⟩

/-- Actual Wick contact for equal Bool is identically zero, also at equal
site and identical slot. Both Twig decoration bits remain arbitrary. -/
lemma sameTag_noContact (B : Oak (Single n)) (s t b : Bool) (i j : Single n) :
    Urn.soar B (Urn.tellX s (b,i)) (Urn.tellX t (b,j)) = 0 := by
  unfold Urn.soar
  rw [(Urn.tellY s (b,i)).2,(Urn.tellY t (b,j)).2]
  simp

/-- Exact gauge covariance for the original charged same-tag block.
It relies on the original iceB, which never used Neutral. -/
lemma sameTag_cov (F : Cipher n) (g : Seat n → SU.group.El)
    (x y : Rock n) (b : Bool) :
    mileT x y b b (paintR false false (tradew n g) F) =
      gemT (g (Cube.node x.1)) b * mileT x y b b F *
      (gemT (g (Cube.node y.1)) b)ᵀ :=
  iceB g F x y b b

end SameTag
end YM.CF.Prism.SameTag
