import Paper.Functional
import Step08ActualOverlapReflection
namespace Paper
open Matrix Complex
noncomputable section
variable {N : ℕ+}

/-- Multiplication by two descends as additive map from Z/n to Z/2n. -/
def doubleInt (n : ℕ) : ℤ →+ ZMod (n*2) where
  toFun z := 2*(z : ZMod (n*2))
  map_zero' := by rw [Int.cast_zero,mul_zero]
  map_add' x y := by rw [Int.cast_add,mul_add]

def doubleCoordNat (n : ℕ) : ZMod n →+ ZMod (n*2) :=
  ZMod.lift n ⟨doubleInt n, by
    change 2 * ((n : ℤ) : ZMod (n*2))=0
    rw [Int.cast_natCast]
    calc
      2*(n : ZMod (n*2)) = ((n*2:ℕ):ZMod (n*2)) := by
        rw [Nat.cast_mul,Nat.cast_two]
        exact mul_comm _ _
      _ = 0 := ZMod.natCast_self (n*2)⟩

theorem doubleCoordNat_apply (n : ℕ) [NeZero n] (x : ZMod n) :
    doubleCoordNat n x=2*(x.val : ZMod (n*2)) := by
  have h : ((x.val : ℤ) : ZMod n)=x := by
    rw [ZMod.natCast_val]
    exact ZMod.intCast_zmod_cast x
  calc
    _ = doubleCoordNat n ((x.val : ℤ) : ZMod n) := congrArg _ h.symm
    _ = _ := by
      unfold doubleCoordNat
      rw [ZMod.lift_coe]
      change 2 * ((x.val : ℤ) : ZMod (n*2))=_
      rw [Int.cast_natCast]

theorem doubleCoordNat_one (n : ℕ) : doubleCoordNat n 1=2 := by
  have h : ((1:ℤ):ZMod n)=1 := Int.cast_one
  rw [← h]
  unfold doubleCoordNat
  rw [ZMod.lift_coe]
  change 2 * ((1:ℤ):ZMod (n*2))=2
  rw [Int.cast_one,mul_one]

def doubleCoord (N : ℕ+) : ZMod N.val →+ ZMod (N*2 : ℕ+).val :=
  doubleCoordNat N.val

theorem doubleCoord_apply (N : ℕ+) (x : ZMod N.val) :
    doubleCoord N x=2*(x.val : ZMod (N*2 : ℕ+).val) :=
  doubleCoordNat_apply N.val x

theorem doubleCoord_one (N : ℕ+) : doubleCoord N 1=2 :=
  doubleCoordNat_one N.val

theorem fineSite_double (x : Lattice N) (i : Fin 4) :
    fineSite x i = doubleCoord N (x i)+1 := by
  change ((2*(x i).val+1:ℕ):ZMod (N*2 : ℕ+).val)=_
  rw [doubleCoord_apply,Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one]

theorem fineSite_step_double (x : Lattice N) (i : Fin 4) :
    fineSite (x+unitStep i)= fineSite x+unitStep i+unitStep i := by
  funext j
  by_cases h : j=i
  · subst j
    simp only [fineSite_double,Pi.add_apply,unitStep,Pi.single_apply,if_true]
    rw [map_add,doubleCoord_one]
    ring
  · simp only [fineSite_double,Pi.add_apply,unitStep,Pi.single_apply,if_neg h]
    rw [map_add,map_zero]
    abel

def doubledReflectSite (cut : Lattice N) (μ : Fin 4) (y : Lattice (N*2)) : Lattice (N*2) :=
  fun i => if i=μ then 2*doubleCoord N (cut i)+4-y i else y i

theorem doubledReflectSite_fineSite (cut : Lattice N) (μ : Fin 4) (x : Lattice N) :
    doubledReflectSite cut μ (fineSite x)=fineSite (reflectSite cut μ x) := by
  funext i
  by_cases h : i=μ
  · subst i
    simp only [doubledReflectSite,reflectSite,cutReflectionCoord,fineSite_double,if_true]
    rw [map_sub,map_add,show 2*cut μ=cut μ+cut μ by ring,map_add,doubleCoord_one]
    ring
  · simp [doubledReflectSite,reflectSite,h,fineSite_double]

private theorem addSubZero {A : Type*} [AddGroup A] (a b : A) : a-(b+0)=a-b+0 := by simp

theorem doubledReflectSite_step (cut : Lattice N) (μ i : Fin 4) (y : Lattice (N*2)) :
    doubledReflectSite cut μ (y+unitStep i)=
      if i=μ then doubledReflectSite cut μ y-unitStep i else doubledReflectSite cut μ y+unitStep i := by
  funext j
  by_cases h : i=μ
  · subst i
    by_cases k : j=μ
    · subst j
      simp [doubledReflectSite,unitStep]
      exact sub_add_eq_sub_sub (2*doubleCoord N (cut μ)+4) (y μ) 1
    · simp [doubledReflectSite,k,unitStep]
      exact (add_zero (y j)).trans (sub_zero (y j)).symm
  · by_cases k : j=μ
    · subst j
      simp [doubledReflectSite,unitStep,h,Ne.symm h]
      exact addSubZero (2*doubleCoord N (cut μ)+4) (y μ)
    · simp [doubledReflectSite,k,h,unitStep]

def doubledReflectGauge (cut : Lattice N) (μ : Fin 4) (U : GaugeField (N*2)) : GaugeField (N*2) :=
  fun e => if e.2=μ then (U (doubledReflectSite cut μ (e.1+unitStep e.2),e.2))⁻¹
    else U (doubledReflectSite cut μ e.1,e.2)

/-- Exact literal two-link product on the doubled gauge grid intertwines the
same cut-preserving reflection on the author fermion grid. -/
theorem actual_fermionLinks_doubled_reflection (cut : Lattice N) (μ : Fin 4)
    (U : GaugeField (N*2)) :
    fermionLinks (doubledReflectGauge cut μ U)=reflectGauge cut μ (fermionLinks U) := by
  funext e
  rcases e with ⟨x,i⟩
  by_cases h : i=μ
  · subst i
    have h2 : doubledReflectSite cut μ (fineSite x+unitStep μ+unitStep μ)=
        fineSite (reflectSite cut μ (x+unitStep μ)) := by
      rw [← fineSite_step_double,doubledReflectSite_fineSite]
    have h1 : doubledReflectSite cut μ (fineSite x+unitStep μ)=
        fineSite (reflectSite cut μ (x+unitStep μ))+unitStep μ := by
      have hh := doubledReflectSite_step cut μ μ (fineSite x+unitStep μ)
      rw [if_pos rfl] at hh
      rw [hh] at h2
      rw [← h2]
      abel
    simp [fermionLinks,doubledReflectGauge,reflectGauge,h1,h2,_root_.mul_inv_rev]
  · have h1 : doubledReflectSite cut μ (fineSite x+unitStep i)=fineSite (reflectSite cut μ x)+unitStep i := by
      rw [doubledReflectSite_step,if_neg h,doubledReflectSite_fineSite]
    simp [fermionLinks,doubledReflectGauge,reflectGauge,h,doubledReflectSite_fineSite,h1]

/-- Actual overlap on the author's doubled gauge input obeys exact linear
coordinate covariance, with the same odd fine-site convention. -/
theorem actual_doubled_overlap_reflection (cut : Lattice N) (μ : Fin 4)
    (U : GaugeField (N*2)) (hU : Regular (fermionLinks U)) :
    actualLinearReflection cut μ (overlap cut (fermionLinks U))=
      overlap cut (fermionLinks (doubledReflectGauge cut μ U)) := by
  rw [actual_fermionLinks_doubled_reflection]
  exact actualOverlap_reflection cut μ (fermionLinks U) hU

#print axioms fineSite_double
#print axioms fineSite_step_double
#print axioms doubledReflectSite_fineSite
#print axioms actual_fermionLinks_doubled_reflection
#print axioms actual_doubled_overlap_reflection
end
end Paper
