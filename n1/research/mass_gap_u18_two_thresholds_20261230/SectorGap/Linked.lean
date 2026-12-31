import SectorGap.CellFloor
import SectorGap.CalibratedSign

/-!
# One selected stress trace yields the asymptotic energy sign

If the sign estimate fails, keep the offending periods, couplings,
cutoff sequences, and the two positive limits. For each requested
accuracy only one of those periods needs an experiment, contact
and cylinder test. The cell may depend on the whole sequence but
must be fixed before the accuracy is chosen.
-/

noncomputable section
open Filter Topology Set LatticeGap LatticeDag.Energy ChargeCalibration
namespace SectorGap.Calibrated
open ZeroGrid

variable {fam : CouplingFamily} {d : Drive fam} (L : Listing d)

def TraceAt (fam : CouplingFamily) (x : ℝ) (i : ℕ) (c : ℕ → ℕ)
    (r a m ε : ℝ) : Prop :=
  ∃ (j : ℕ → ℕ) (Θ : Stress), StrictMono j ∧
    ContactLimit a m r ((fam.tr fam.lo).side i ^ 4) Θ ∧
    Nonempty (LatticeTrace fam x i (c ∘ j) Θ) ∧
    Reflected (fam.tr x) i (c ∘ j) m ε

def LinkedOn (n₀ M : ℝ) (J : Set ℝ) : Prop :=
  ∀ (K : ℝ) (p : ℕ → ℕ), StrictMono p → ∀ (x D r : ℕ → ℝ) (c : ℕ → ℕ → ℕ),
    (∀ h, x h ∈ Ioo fam.lo fam.hi ∧ x h ∈ J ∧ StrictMono (c h) ∧
      Reads L (p h) (x h) (c h) (D h) (r h) ∧
      Real.exp (-(FromMoments.vol fam (p h) * K)) ≤ D h) →
    ∃ k b, ∀ ε > 0, ∃ h a m,
      CellAt fam n₀ M k b (p h) (D h) a m ∧ TraceAt fam (x h) (p h) (c h) (r h) a m ε

def Linked (n₀ M : ℝ) : Prop := LinkedOn L n₀ M univ

variable {L : Listing d} {n₀ M K : ℝ}

theorem from_limits {i : ℕ} {x H r e : ℝ} {c : ℕ → ℕ} (hx : x ∈ Ioo fam.lo fam.hi)
    (t : LimitsAt L.scalar.disk x i c H r e) (b : H ≤ K) :
    Reads L i x c (Real.exp (-(FromMoments.vol fam i * H))) r ∧
    Real.exp (-(FromMoments.vol fam i * K)) ≤ Real.exp (-(FromMoments.vol fam i * H)) :=
  ⟨⟨Real.exp_pos _,t.pos,t.vacuum.congr (fun j =>
    (vacuum L i (Ioo_subset_Icc_self hx) (c j)).symm),t.ratio⟩,
   Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left b (FromMoments.vol_pos fam i).le))⟩

theorem use_trace {i : ℕ} {x H r e a m ε : ℝ} {c : ℕ → ℕ}
    (rate : d.Rate) (hx : x ∈ Ioo fam.lo fam.hi)
    (t : LimitsAt L.scalar.disk x i c H r e) (ha : 0 < a)
    (h : TraceAt fam x i c r a m ε) : -e * a ≤ 84772 * ε := by
  obtain ⟨j,Θ,hj,contact,trace,panel⟩ := h
  have fact : Realized L.scalar.disk x i c r a m := ⟨j,Θ,hj,contact,trace⟩
  have eq := energy_eq (L.rate_iff.mp rate) hx t ha fact
  rw [eq,neg_div,neg_neg,div_mul_cancel₀ _ ha.ne']
  exact panel.upper

theorem LinkedOn.nonneg {J : Set ℝ} (h : LinkedOn L n₀ M J) (hn : 0 < n₀) (rate : d.Rate) :
    ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ Ioo fam.lo fam.hi, x ∈ J →
      ∀ c, StrictMono c → ∀ H r e, LimitsAt L.scalar.disk x i c H r e → H ≤ K → -e ≤ ε := by
  intro K ε he
  by_contra no
  obtain ⟨p,hp,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp no)
  have select (j : ℕ) : ∃ x c H r e, x ∈ Ioo fam.lo fam.hi ∧ x ∈ J ∧ StrictMono c ∧
      LimitsAt L.scalar.disk x (p j) c H r e ∧ H ≤ K ∧ ε < -e := by
    have b := bad j
    push_neg at b
    obtain ⟨x,hx,hj,c,hc,H,r,e,t,u,v⟩ := b
    exact ⟨x,c,H,r,e,hx,hj,hc,t,u,v⟩
  choose x c H r e t using select
  let D (j : ℕ) := Real.exp (-(FromMoments.vol fam (p j) * H j))
  obtain ⟨k,b,u⟩ := h K p hp x D r c (fun j =>
    ⟨(t j).1,(t j).2.1,(t j).2.2.1,from_limits (t j).1 (t j).2.2.2.1 (t j).2.2.2.2.1⟩)
  obtain ⟨δ,hd,price⟩ := cell_floor L hn M K k b
  obtain ⟨j,a,m,F,X⟩ := u (ε*δ/84772) (by positivity)
  obtain ⟨hx,_,_,v,w,l⟩ := t j
  have da := price (p j) (x j) hx (c j) (H j) (r j) (e j) v w a m F
  have pos := hd.trans_le da
  have low := (mul_le_mul_of_nonneg_left da he.le).trans_lt (mul_lt_mul_of_pos_right l pos)
  have high := use_trace rate hx v pos X
  linarith only [low,high]

theorem Linked.sign (h : Linked L n₀ M) (hn : 0 < n₀) (rate : d.Rate) :
    EnergyNonneg L.scalar.disk := by
  intro K ε he
  filter_upwards [LinkedOn.nonneg h hn rate K ε he] with i t
  exact fun x hx => t x hx (mem_univ _)

end SectorGap.Calibrated

#print axioms SectorGap.Calibrated.from_limits
#print axioms SectorGap.Calibrated.use_trace
#print axioms SectorGap.Calibrated.LinkedOn.nonneg
#print axioms SectorGap.Calibrated.Linked.sign
