import YM.CF.Prism.Gale
import YM.CF.Urn.Haven
import YM.CF.Haro.Cargo
import YM.CF.Haro.Wind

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

abbrev DistinctPair (κ : Type*) := {p:κ×κ // p.1≠p.2}
abbrev IncreasingPair (κ : Type*) [LT κ] := {p:κ×κ // p.1<p.2}

def orderPair : DistinctPair κ ≃ IncreasingPair κ × Bool where
  toFun p := if h:p.val.1<p.val.2 then (⟨p.val,h⟩,true)
    else (⟨(p.val.2,p.val.1),(lt_or_gt_of_ne p.property).resolve_left h⟩,false)
  invFun p := if p.2 then ⟨p.1.val,ne_of_lt p.1.property⟩
    else ⟨(p.1.val.2,p.1.val.1),(ne_of_lt p.1.property).symm⟩
  left_inv := by
    intro p
    dsimp only
    split <;> simp
  right_inv := by
    rintro ⟨p,b⟩
    cases b
    · dsimp only
      rw [dif_neg (not_lt_of_ge p.property.le)]
      rfl
    · dsimp only
      rw [dif_pos p.property]

def labelPair (b : Bool) (p : IncreasingPair κ) : Finset (Bool × κ) :=
  {(b,p.val.1),(b,p.val.2)}

lemma labelPair_injective (b : Bool) : Injective (labelPair (κ:=κ) b) := by
  intro p q h
  have h₁ : p.val.1=q.val.1 ∨ p.val.1=q.val.2 := by
    have hi : (b,p.val.1)∈labelPair b q :=
      h ▸ (show (b,p.val.1)∈labelPair b p from by simp [labelPair])
    simpa [labelPair] using hi
  have h₂ : p.val.2=q.val.1 ∨ p.val.2=q.val.2 := by
    have hi : (b,p.val.2)∈labelPair b q :=
      h ▸ (show (b,p.val.2)∈labelPair b p from by simp [labelPair])
    simpa [labelPair] using hi
  rcases h₁ with ha|ha <;> rcases h₂ with hb|hb
  · exact False.elim ((ne_of_lt p.property) (ha.trans hb.symm))
  · exact Subtype.ext (Prod.ext ha hb)
  · exact False.elim ((not_lt_of_ge q.property.le) (ha ▸ hb ▸ p.property))
  · exact False.elim ((ne_of_lt p.property) (ha.trans hb.symm))

/-- Exact factor of two for the actual ordered, distinct equal-tag labels.
    The half coefficient removes precisely this multiplicity. -/
lemma ordered_price (b : Bool) (f : Finset (Bool × κ) → ℝ) :
    (∑ p : DistinctPair κ, f {(b,p.val.1),(b,p.val.2)}) =
      2 * ∑ p : IncreasingPair κ, f (labelPair b p) := by
  classical
  calc
    _ = ∑ p : IncreasingPair κ × Bool, f (labelPair b p.1) := by
      apply Fintype.sum_equiv orderPair _ _
      intro p
      unfold orderPair
      split
      · rfl
      · apply congrArg f
        ext x
        simp [labelPair,or_comm]
    _ = 2 * ∑ p : IncreasingPair κ, f (labelPair b p) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_bool, ← two_mul, ← Finset.mul_sum]

lemma half_ordered_price_le (b : Bool) (f : Finset (Bool × κ) → ℝ)
    (hf : ∀ K, 0≤f K) :
    (1/2:ℝ) * (∑ p : DistinctPair κ, f {(b,p.val.1),(b,p.val.2)}) ≤
      ∑ K : Finset (Bool × κ), f K := by
  classical
  rw [ordered_price]
  have hz : (1/2:ℝ) * (2 * ∑ p : IncreasingPair κ, f (labelPair b p)) =
      ∑ p : IncreasingPair κ, f (labelPair b p) := by ring
  rw [hz,← Finset.sum_image (labelPair_injective b).injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun K _ _=>hf K)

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
section ActualWings
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Lat Stationary Rush Scroll Drapes Peaks Dial Paige Brace Vault Font Spire Nacre Ember Pec
open Tap Yaw Levier Rill Branch Laic Haro
variable {c f : Side}

def openTrue (U : Matrix (Single f) (Single c) ℂ)
    (K : Op (Single f)) : Op (Single c) := Uᴴ * K * U.map star
def openFalse (V : Matrix (Single f) (Single c) ℂ)
    (K : Op (Single f)) : Op (Single c) := Vᵀ * K * V

lemma adjoint_bar (V : Matrix (Single f) (Single c) ℂ) :
    (V.map star)ᴴ = Vᵀ := by
  ext i j
  simp

/-- Both charged root tariffs are the original arbitrary-wing leaven bound,
with the exact conjugation of the right particle or left hole wing. -/
lemma openTrue_price (m : ℕ) (G : Ratio c f) (K : Op (Single f))
    (U : Matrix (Single f) (Single c) ℂ) (δ R a : ℝ)
    (hK : ∀ x : Single f, paidX (perk m x) (fun y=>K x y) ≤ δ)
    (hU : ∀ x : Single c, ∑ y : Single f,Tap.streak G m y x * ‖U y x‖≤a)
    (hV : ∀ x : Single f, ∑ y : Single c,Tap.streak G m x y * ‖U x y‖≤R)
    (x : Single c) (hR:0≤R) (hδ:0≤δ) :
    paidX (perk m x) (fun y=>openTrue U K x y) ≤ a*((2:ℝ)^m*(δ*R)) := by
  unfold openTrue
  apply Haro.leaven m G K hK U (U.map star) hU _ x hR hδ
  intro i
  simpa only [Matrix.map_apply,norm_star] using hV i

lemma openFalse_price (m : ℕ) (G : Ratio c f) (K : Op (Single f))
    (V : Matrix (Single f) (Single c) ℂ) (δ R a : ℝ)
    (hK : ∀ x : Single f, paidX (perk m x) (fun y=>K x y) ≤ δ)
    (hV : ∀ x : Single c, ∑ y : Single f,Tap.streak G m y x * ‖V y x‖≤a)
    (hW : ∀ x : Single f, ∑ y : Single c,Tap.streak G m x y * ‖V x y‖≤R)
    (x : Single c) (hR:0≤R) (hδ:0≤δ) :
    paidX (perk m x) (fun y=>openFalse V K x y) ≤ a*((2:ℝ)^m*(δ*R)) := by
  unfold openFalse
  rw [←adjoint_bar V]
  apply Haro.leaven m G K hK (V.map star) V _ hW x hR hδ
  intro i
  simpa only [Matrix.map_apply,norm_star] using hV i

variable {t : ℝ} (G : Ratio c f) (Y : cro G t) (W : Meter TailB G t)

/-- Complete native Bloom/Haro support wings, including the original
signed AP periodization already contained in openQ. -/
def actualWing (J : Finset (Support (More f))) (b : Bool) :
    Matrix (Single f) (Single c) ℂ := ∑ X∈J,Haro.openQ G Y W X b

def actualTrue (J : Finset (Support (More f))) (K : Op (Single f)) :
    Cipher c := quadraticCipher true (openTrue (actualWing G Y W J true) K)
def actualFalse (J : Finset (Support (More f))) (K : Op (Single f)) :
    Cipher c := quadraticCipher false (openFalse (actualWing G Y W J false) K)

/-- The actual, completely assembled quadratic is exactly its skew read,
also when individual labeled path matrices are not skew. -/
lemma actualTrue_read (J : Finset (Support (More f))) (K : Op (Single f))
    (i j : Single c) :
    portB (actualTrue G Y W J K).val (true,i) (true,j) =
      (1/2:ℂ)*(openTrue (actualWing G Y W J true) K i j -
                openTrue (actualWing G Y W J true) K j i) :=
  quadratic_port _ _ _ _

lemma actualFalse_read (J : Finset (Support (More f))) (K : Op (Single f))
    (i j : Single c) :
    portB (actualFalse G Y W J K).val (false,i) (false,j) =
      (1/2:ℂ)*(openFalse (actualWing G Y W J false) K i j -
                openFalse (actualWing G Y W J false) K j i) :=
  quadratic_port _ _ _ _

end ActualWings
end YM.CF.Prism.SameTag
