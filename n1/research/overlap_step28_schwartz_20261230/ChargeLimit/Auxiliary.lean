import Paper.Charge
import ChargeLimit.CutoffOdd

/-! Two copies of the Grassmann variables. The first copy is the
independent auxiliary Gaussian. The second is the physical gluino.
We keep the order of the product even for mixtures of odd letters. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Finite
variable {N : ℕ+}

abbrev Double (N : ℕ+) := Grass (Component N ⊕ Component N)

def aux (p : Component N) : Double N := gen (Sum.inl p)
def realGen (p : Component N) : Double N := gen (Sum.inr p)

def physical (N : ℕ+) : Grassmann N →ₐ[ℂ] Double N := Paper.subst (fromCols 0 1)
def shiftedField (N : ℕ+) : Grassmann N →ₐ[ℂ] Double N := Paper.subst (fromCols 1 1)

lemma physical_gen (p : Component N) : physical N (gluino p) = realGen p := by
  change Paper.subst (fromCols 0 1) (gen p) = gen (Sum.inr p)
  rw [subst_gen]
  simp [Matrix.one_apply]

lemma shifted_gen (p : Component N) : shiftedField N (gluino p) = aux p + realGen p := by
  change Paper.subst (fromCols 1 1) (gen p) = gen (Sum.inl p) + gen (Sum.inr p)
  rw [subst_gen]
  simp [Matrix.one_apply]

def Apart (x : Lattice N) (Y : Double N) : Prop :=
  ∀ p : Component N, p.1 = x → deriv (Sum.inl p) Y = 0

variable {x : Lattice N} {Y W : Double N}

lemma apart_one (x : Lattice N) : Apart x 1 :=
  fun _ _ => deriv_one _

lemma Apart.add (h : Apart x Y) (g : Apart x W) : Apart x (Y + W) :=
  fun p hp => by rw [map_add,h p hp,g p hp,add_zero]

lemma Apart.smul (h : Apart x Y) (c : ℂ) : Apart x (c • Y) :=
  fun p hp => by rw [map_smul,h p hp,smul_zero]

lemma apart_sum {ι : Type*} {A : ι → Double N} {s : Finset ι}
    (h : ∀ i, Apart x (A i)) : Apart x (∑ i ∈ s, A i) :=
  fun p hp => by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => h i p hp

lemma Apart.real (h : Apart x Y) (q : Component N) : Apart x (Y * realGen q) := by
  intro p hp
  simp only [realGen,deriv_gen,reduceCtorEq,if_false,h p hp,zero_mul,sub_zero]

lemma Apart.aux (h : Apart x Y) {q : Component N} (hq : q.1 ≠ x) :
    Apart x (Y * aux q) := by
  intro p hp
  have e : p ≠ q := fun h => hq (h ▸ hp)
  rw [Finite.aux,deriv_gen,if_neg (fun he => e (Sum.inl.inj he)),h p hp,zero_mul,sub_zero]

lemma Apart.shifted (h : Apart x Y) {q : Component N} (hq : q.1 ≠ x) :
    Apart x (Y * shiftedField N (gluino q)) := by
  rw [shifted_gen,mul_add]
  exact (h.aux hq).add (h.real _)

lemma Apart.physical (h : Apart x Y) (A : Grassmann N) :
    Apart x (Y * physical N A) := by
  induction A using grass_induction with
  | one => rwa [map_one,mul_one]
  | add u v hu hv => rw [map_add,mul_add]; exact hu.add hv
  | smul z u hu => rw [map_smul,mul_smul_comm]; exact hu.smul _
  | mul u p hu =>
    rw [map_mul,← mul_assoc]
    change Apart x (_ * Finite.physical N (gluino p))
    rw [physical_gen]
    exact hu.real p

lemma move_aux (p : Component N) (A : Grassmann N) :
    aux p * physical N A = physical N (flip N A) * aux p := by
  induction A using grass_induction with
  | one => simp
  | add u v hu hv => rw [map_add,map_add,map_add,mul_add,add_mul,hu,hv]
  | smul z u hu => rw [map_smul,map_smul,map_smul,mul_smul_comm,smul_mul_assoc,hu]
  | mul u q hu =>
    change _ * physical N (u * gluino q) = physical N (flip N (u * gluino q)) * _
    have hs : aux p * realGen q = -(realGen q * aux p) := gen_swap _ _
    rw [map_mul,map_mul,map_mul,flip_gluino,map_neg,physical_gen,← mul_assoc,hu,mul_assoc,hs,
      mul_neg,mul_neg,neg_mul,mul_assoc]

end ChargeLimit.Finite
