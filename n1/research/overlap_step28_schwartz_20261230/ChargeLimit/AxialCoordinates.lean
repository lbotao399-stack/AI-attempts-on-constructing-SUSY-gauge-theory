import ChargeLimit.AxialDichotomy

/-! The generator hypothesis can be recovered from an upper rank bound
of two and a single odd order parameter. All tests of the quotient
are made on the given aggregate. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.GNS.Split
open Physical Ordered
variable {m : Word → ℂ} {k : ℕ} (A : Split m k)

theorem vanishes {u : Formal} (hu : u ∈ compactSums) :
    Vanishes m u ↔ ∀ i, readSum (A.M i) u = 0 := by
  have hs := Eventually.of_forall (f:=ae A.law) A.basic
  rw [A.word_mean.compact.vanishes hs hu,A.ae_iff]
  simp only [A.number]

theorem generates {j : ℕ} {v : Fin j → Word} (hc : ∀ t, CompactWord (v t))
    (h : ∀ w : Word, CompactWord w → ∃ a : Fin j → ℂ,
      ∀ i, A.M i w = ∑ t, a t * A.M i (v t)) : Generates m v := by
  refine ⟨hc,fun w hw => ?_⟩
  obtain ⟨a,ha⟩ := h w hw
  refine ⟨a,(A.vanishes (compactSums.sub_mem (compact_ket hw)
    (compactSums.sum_mem fun i _ => compactSums.smul_mem _ (compact_ket (hc i))))).mpr ?_⟩
  intro i
  simpa only [map_sub,read_ket,map_sum,map_smul,smul_eq_mul,sub_eq_zero] using ha i

lemma constant (w : Word) (z : ℂ) (hz : ∀ i, A.M i w = z) : m w = z := by
  rw [A.mean]
  simp only [hz,← Finset.sum_mul,← Complex.ofReal_sum,A.total,Complex.ofReal_one,one_mul]

theorem generates_unit (hn : A.n ≤ 1) : AxialFrame m := by
  refine ⟨1,fun _ => [],A.generates (fun _ e he => by simp at he) ?_,fun _ => Or.inl rfl⟩
  intro w _
  refine ⟨fun _ => m w,fun i => ?_⟩
  have he : m w = A.M i w := A.constant w _ (fun j =>
    congrArg (fun t => A.M t w) (Fin.ext (by omega)))
  simp [A.unit,he]

lemma exhaustive (hn : A.n ≤ 2) {i j : Fin A.n} (hne : i ≠ j) (t : Fin A.n) :
    t = i ∨ t = j := by
  rw [Fin.ext_iff,Fin.ext_iff]
  rw [Ne,Fin.ext_iff] at hne
  omega

theorem generates_pair (hn : A.n ≤ 2) {w : Word} (hc : CompactWord w)
    (ho : OddProduct w) {i j : Fin A.n} (hd : A.M i w ≠ A.M j w) : AxialFrame m := by
  let v : Fin 2 → Word := ![[],w]
  have hv : ∀ t, CompactWord (v t) := by
    intro t
    fin_cases t
    · exact fun e he => by simp [v] at he
    exact hc
  have hw : ∀ t, v t = [] ∨ OddProduct (v t) := by
    intro t
    fin_cases t
    · exact Or.inl rfl
    exact Or.inr ho
  refine ⟨2,v,A.generates hv ?_,hw⟩
  intro u _
  let a := (A.M i u - A.M j u) / (A.M i w - A.M j w)
  have ha : a * (A.M i w - A.M j w) = A.M i u - A.M j u :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hd)
  refine ⟨![A.M i u - a * A.M i w,a],fun t => ?_⟩
  have hne : i ≠ j := fun e => hd (e ▸ rfl)
  simp only [Fin.sum_univ_two,v,Matrix.cons_val_zero,Matrix.cons_val_one,A.unit,mul_one]
  rcases A.exhaustive hn hne t with rfl | rfl
  · ring
  linear_combination ha

end ChargeLimit.GNS.Split
