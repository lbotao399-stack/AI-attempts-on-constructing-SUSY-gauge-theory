import SectorGap.ContactSecond

/-!
# A short odd path cannot close on the torus

Count the positive and negative steps modulo n by summing the four
coordinates. Spin and color are arbitrary. There is no need to remove
the antiperiodic seam or to assume an even period.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered
open scoped Matrix
namespace SectorGap.LocalOrder

variable {n : ℕ} [NeZero n]

def level (x : Site n) : Fin n := x.1 + x.2.1 + x.2.2.1 + x.2.2.2

theorem advanced (x : Site n) (μ : Fin 4) : level (advance x μ) = level x + 1 := by
  fin_cases μ <;> simp [advance,level] <;> abel

theorem travel (U : Config n) (ds : List (Fin 4)) (i j : Slot n)
    (h : spinDiffs U ds i j ≠ 0) :
    ∃ a b : ℕ, a + b = ds.length ∧ level i.1 + (a : Fin n) = level j.1 + (b : Fin n) := by
  induction ds generalizing i with
  | nil =>
    have e : i = j := by
      by_contra d
      exact h (by simp [spinDiffs,Matrix.one_apply,d])
    exact ⟨0,0,rfl,by rw [e]⟩
  | cons μ ds ih =>
    change (wilsonDiff U μ * spinDiffs U ds) i j ≠ 0 at h
    rw [Matrix.mul_apply] at h
    obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨f,g⟩ := mul_ne_zero_iff.mp hk
    obtain ⟨a,b,t,e⟩ := ih k g
    rcases either_step f with s|s
    · refine ⟨a+1,b,by simp only [List.length_cons]; omega,?_⟩
      rw [← e,s,advanced,Nat.cast_add,Nat.cast_one]
      abel
    refine ⟨a,b+1,by simp only [List.length_cons]; omega,?_⟩
    rw [s,advanced,Nat.cast_add,Nat.cast_one]
    calc
      _ = level k.1 + a + 1 := by abel
      _ = _ := by rw [e]; abel

theorem parity_obstruction {u v : ℕ} (h : u + v < n)
    (e : (u : Fin n) = (v : Fin n)) : Even (u + v) := by
  have m := congrArg Fin.val e
  rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : u < n),
    Nat.mod_eq_of_lt (by omega : v < n)] at m
  exact ⟨u,by rw [m]⟩

theorem distinct_sites (U : Config n) (ds es : List (Fin 4))
    (h : ds.length + es.length < n) (o : Odd (ds.length + es.length))
    (i j k l : Slot n) (e : j.1 = i.1)
    (a : spinDiffs U ds i k ≠ 0) (b : spinDiffs U es j l ≠ 0) :
    k.1 ≠ l.1 := by
  intro f
  obtain ⟨p,q,t,d⟩ := travel U ds i k a
  obtain ⟨r,s,u,g⟩ := travel U es j l b
  rw [e] at g
  rw [f] at d
  have eq : ((p+s : ℕ) : Fin n) = ((r+q : ℕ) : Fin n) := by
    apply add_left_cancel (a := level i.1)
    rw [Nat.cast_add,Nat.cast_add,← add_assoc,d,← add_assoc (level i.1),g]
    abel
  have ev := parity_obstruction (by omega : (p+s)+(r+q) < n) eq
  rw [show (p+s)+(r+q) = ds.length + es.length by omega] at ev
  exact (Nat.not_even_iff_odd.mpr o) ev

theorem odd_kernel (U : Config n) (ds es : List (Fin 4))
    (h : ds.length + es.length < n) (o : Odd (ds.length + es.length))
    (i j : Slot n) (e : j.1 = i.1) :
    (spinDiffs U ds * (contact (n := n)) * (spinDiffs U es)ᵀ) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  rw [Matrix.mul_apply,Finset.sum_mul,Matrix.transpose_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases a : spinDiffs U ds i k = 0
  · rw [a,zero_mul,zero_mul]
  by_cases b : spinDiffs U es j l = 0
  · rw [b,mul_zero]
  rw [apart k l (distinct_sites U ds es h o i j k l e a b),mul_zero,zero_mul]

theorem odd_pair (ds es : List (Fin 4))
    (h : ds.length + es.length < n) (o : Odd (ds.length + es.length))
    (i j : Slot n) (e : j.1 = i.1) :
    Removed (fun U => row (spinDiffs U ds i) * row (spinDiffs U es j)) :=
  unchanged fun U => by rw [rows,odd_kernel U ds es h o i j e,zero_smul,sub_zero]

theorem third_order (hn : 4 ≤ n) (x : Site n) (p q : Factor)
    (h : p.1.weight + q.1.weight ≤ 13) :
    Removed (fun U => factorAt U x p * factorAt U x q) := by
  by_cases t : p.1.weight + q.1.weight ≤ 11
  · exact twice_differentiated (by omega) x p q t
  rcases pair_cases x p q with z|⟨ds,es,i,j,a,b,rfl,rfl⟩
  · exact z
  simp only [Letter.weight] at h t
  exact odd_pair ds es (by omega) ⟨1,by omega⟩ (x,i,a) (x,j,b) rfl

end SectorGap.LocalOrder

#print axioms SectorGap.LocalOrder.advanced
#print axioms SectorGap.LocalOrder.travel
#print axioms SectorGap.LocalOrder.parity_obstruction
#print axioms SectorGap.LocalOrder.distinct_sites
#print axioms SectorGap.LocalOrder.odd_kernel
#print axioms SectorGap.LocalOrder.odd_pair
#print axioms SectorGap.LocalOrder.third_order
