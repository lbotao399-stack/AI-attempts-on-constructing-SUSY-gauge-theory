import Recovered.Symplectic

/-! Primitive paired labels imply reality after summation. Individual colored coefficients may be complex. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot spinJ)
open XuGap.ActualStationaryReflectedPair948 XuGap.ActualStationaryReflectedPairReality948
open XuGap.ActualNativeQuaternionicMatrix
variable {n : ℕ}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryGeneratedJetRoster948
open XuGap.ActualStationaryJetReality948
variable {k : ℕ} {M L : Type}

def paired (F : Family (Slot n) M L k) : Prop :=
  ∀ i j, ∃ e : L ≃ L, ∀ l,
    F.coefficient i (mate j) l * -phase j = phase i * star (F.coefficient (mate i) j (e l)) ∧
    (F.marks i (mate j) l).Perm (F.marks (mate i) j (e l))

theorem mark_real [NeZero n] (A : Config n) (z : M → LoopSlot n) (m : M) :
    star (sample A z m) = sample A z m := by
  unfold sample
  cases z m <;> simp only [LoopSlot.read,Complex.star_def,Complex.conj_ofReal]

theorem word_real {u : M → ℂ} (h : ∀ m, star (u m) = u m) (l : List M) :
    star (l.map u).prod = (l.map u).prod := by
  induction l with
  | nil => simp
  | cons m l ih =>
    rw [List.map_cons,List.prod_cons,star_mul,ih,h,mul_comm]

theorem paired_eval {F : Family (Slot n) M L k} (g : paired F)
    {u : M → ℂ} (h : ∀ m, star (u m) = u m) :
    jReal pairPhysical (F.read u) := by
  apply (physical_reality _).mpr
  intro i j
  obtain ⟨e,v⟩ := g i j
  simp only [Family.read,tsum_star]
  rw [← tsum_mul_right,← tsum_mul_left]
  rw [← e.tsum_eq (fun l => phase i *
    star (eval u (F.coefficient (mate i) j l) (F.marks (mate i) j l)))]
  apply tsum_congr
  intro l
  rw [eval,eval,star_mul,word_real h,((v l).2.map u).prod_eq]
  have f := (v l).1
  linear_combination ((F.marks (mate i) j (e l)).map u).prod * f

def realInput (P : Packet (Slot n) M) := paired P.p0 ∧ paired P.p1 ∧ paired P.p2

theorem real_read [NeZero n] {P : Packet (Slot n) M} (g : realInput P)
    (A : Config n) (z : M → LoopSlot n) :
    realJet pairPhysical (P.read (sample A z)) :=
  ⟨paired_eval g.1 (mark_real A z),paired_eval g.2.1 (mark_real A z),
    paired_eval g.2.2 (mark_real A z)⟩

#print axioms XuGap.MagneticGrid.Recovered.paired
#print axioms XuGap.MagneticGrid.Recovered.mark_real
#print axioms XuGap.MagneticGrid.Recovered.word_real
#print axioms XuGap.MagneticGrid.Recovered.paired_eval
#print axioms XuGap.MagneticGrid.Recovered.realInput
#print axioms XuGap.MagneticGrid.Recovered.real_read

end XuGap.MagneticGrid.Recovered
end
