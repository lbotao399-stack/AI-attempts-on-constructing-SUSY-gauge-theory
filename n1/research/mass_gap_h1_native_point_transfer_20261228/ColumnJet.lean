import D4Bridge.PairSimple

/-! An algebraic first derivative tested against every linear functional. Multiplication by a fixed element can be placed on the test side. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical
variable {R : Type} [CommRing R] [Algebra ℂ R]
def columnJet (f : ℂ → R) (d : R) : Prop :=
  ∀ p : Module.Dual ℂ R, HasDerivAt (fun z => p (f z)) (p d) 0

theorem column_membership {f : ℂ → R} {d : R} (h : columnJet f d)
    {S : Submodule ℂ R} (hs : ∀ z, f z ∈ S) : d ∈ S := by
  by_contra hd
  obtain ⟨p,hp,hn⟩ := S.exists_dual_map_eq_bot_of_nmem hd inferInstance
  have he : (fun z => p (f z)) = fun _ => 0 := by
    funext z
    apply (Submodule.mem_bot ℂ).mp
    rw [← hn]
    exact ⟨_,hs z,rfl⟩
  have h' := h p
  rw [he] at h'
  exact hp (h'.unique (hasDerivAt_const _ _))

theorem column_step {f : ℂ → R} {d : R} (h : columnJet f d) (a b : R) :
    columnJet (fun z => (a + z • b) * f z) (a*d + b*f 0) := by
  intro p
  have e := (h (p.comp (LinearMap.mul ℂ R a))).add
    ((hasDerivAt_id' (0 : ℂ)).mul (h (p.comp (LinearMap.mul ℂ R b))))
  simpa [add_mul,smul_mul_assoc] using e

theorem column_power {f : ℂ → R} {d : R} (h : columnJet f d) (a b : R) (k : ℕ) :
    columnJet (fun z => (a + z • b)^k * f z)
      (a^k*d + (k : ℂ) • (a^(k-1)*b*f 0)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have e := column_step ih a b
    simp only [zero_smul,add_zero] at e
    simp only [pow_succ',Nat.add_sub_cancel,mul_assoc]
    convert e using 1
    cases k <;> simp [Algebra.smul_def,add_mul,pow_succ]
    ring

theorem column_mixed (a b c e : R) (i j : ℕ) :
    columnJet (fun z => (a + z • b)^i * (c + z • e)^j)
      ((i : ℂ) • (a^(i-1)*c^j*b) + (j : ℂ) • (a^i*c^(j-1)*e)) := by
  have h : columnJet (fun _ => (1 : R)) 0 :=
    fun p => by simpa using (hasDerivAt_const (0 : ℂ) (p 1))
  have r := column_power (column_power h c e j) a b i
  simp only [zero_smul,add_zero,mul_one,mul_zero,zero_add] at r
  convert r using 1
  simp only [Algebra.smul_def]
  ring

#print axioms XuGap.NativeSchwartz.columnJet
#print axioms XuGap.NativeSchwartz.column_membership
#print axioms XuGap.NativeSchwartz.column_step
#print axioms XuGap.NativeSchwartz.column_power
#print axioms XuGap.NativeSchwartz.column_mixed
end XuGap.NativeSchwartz
