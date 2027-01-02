import SelectedSector.ResidualEnvelope

/-! Schedule common §1, residue classes of the original cutoff set.
The modulus of the next plateau can be prescribed in advance. The
lower bound on its entrance may depend on the chosen current cutoff. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000


def Recurs (S : Set ℕ) (b k : ℕ) : Prop :=
  ∃ᶠ m in atTop, m ∈ S ∧ b ≡ m [MOD k]

theorem recurring_points {S : Set ℕ} (h : ∃ᶠ n in atTop, n ∈ S) {k : ℕ} (hk : 0 < k) :
    ∃ᶠ n in atTop, n ∈ S ∧ Recurs S n k := by
  have h₁ : ∃ i : Fin k, ∃ᶠ n in atTop, n ∈ S ∧ n % k = i.val := by
    by_contra ht
    have ha : ∀ᶠ n in atTop, ∀ i : Fin k, ¬ (n ∈ S ∧ n % k = i.val) := by
      apply eventually_all.mpr
      intro i
      exact not_frequently.mp (fun hi => ht ⟨i,hi⟩)
    obtain ⟨m,hm,he⟩ := (h.and_eventually ha).exists
    exact he ⟨m % k, Nat.mod_lt _ hk⟩ ⟨hm,rfl⟩
  obtain ⟨i,hi⟩ := h₁
  refine hi.mono fun n hn => ⟨hn.1,?_⟩
  exact hi.mono fun m hm => ⟨hm.1, hn.2.trans hm.2.symm⟩

theorem recurring_steps {P : ℕ → Prop} {b k : ℕ}
    (h : ∃ᶠ m in atTop, P m ∧ b ≡ m [MOD k]) :
    ∃ᶠ n in atTop, P (b + k*n) := by
  apply frequently_atTop.mpr
  intro t
  obtain ⟨m,hm,hp,he⟩ := frequently_atTop'.mp h (b + k*t)
  have hle : b ≤ m := by omega
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_dvd' hle).mp he
  have hmn : m = b + k*n := by omega
  have ht : t ≤ n := by
    by_contra! htn
    have hsmall := Nat.mul_le_mul_left k htn.le
    omega
  exact ⟨n,ht,hmn ▸ hp⟩

theorem Recurs.points {S : Set ℕ} {b k : ℕ} (h : Recurs S b k) :
    ∃ᶠ n in atTop, b + k*n ∈ S := recurring_steps (P := fun x => x ∈ S) h

theorem Recurs.next {S : Set ℕ} {b k l : ℕ} (h : Recurs S b k) (hl : 0 < l) :
    ∃ᶠ n in atTop, Recurs S (b + k*n) l := by
  have hu := recurring_points (S := {m | m ∈ S ∧ b ≡ m [MOD k]}) h hl
  apply recurring_steps (P := fun x => Recurs S x l)
  refine hu.mono fun m hm => ⟨?_,hm.1.2⟩
  exact hm.2.mono fun t ht => ⟨ht.1.1,ht.2⟩

#print axioms XuGap.SelectedSector.Recurs
#print axioms XuGap.SelectedSector.recurring_points
#print axioms XuGap.SelectedSector.recurring_steps
#print axioms XuGap.SelectedSector.Recurs.points
#print axioms XuGap.SelectedSector.Recurs.next
end XuGap.SelectedSector
