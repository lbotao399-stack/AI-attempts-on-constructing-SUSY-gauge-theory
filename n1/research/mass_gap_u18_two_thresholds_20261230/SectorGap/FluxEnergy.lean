import SectorGap.FluxWords
import SectorGap.FluxAverage
import SectorGap.GridEnergy

/-!
# From current measurements to the two family estimates

Keep the period fixed throughout each cutoff test. The positive floors
select subfamilies without mentioning the limiting energy. Only a further
cofinal sequence of good measurements is needed on each such subfamily.
-/

noncomputable section
local instance (priority := 2000) measureFluxEnergy : MeasurableSpace GoT.E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
open Filter Topology Set MeasureTheory GoT LatticeGap LatticeDag LatticeDag.Energy
namespace SectorGap.FluxTest

section Charge

variable {tr : Trajectory} {X : Box tr} {i : ℕ} {a : ℝ} {c : ℕ → ℕ}

/-- The same unscaled log derivative as in Energy.LimitsAt, with the
minus sign of the inward plateau derivative. -/
def Matches (X : Box tr) (i : ℕ) (a : ℝ) (c : ℕ → ℕ) : Prop :=
  ∀ α, Tendsto (fun j =>
    (∑ ν, X.entry i (c j) α ν) + ((a * energy tr i (c j) : ℝ) : ℂ)) atTop (𝓝 0)

/-- The sign and factor of two follow from the time spin matrix and
the unit-integral plateau. This helper does not assume a limit for
the energy in Matches itself. -/
theorem of_diagonal {e : ℝ} (he : Tendsto (fun j => energy tr i (c j)) atTop (𝓝 e))
    (h : ∀ α, Tendsto (fun j => ∑ ν, X.entry i (c j) α ν) atTop
      (𝓝 (-(a : ℂ) * e * tm 0 α α * ∫ x, X.g x))) :
    Matches X i a c := by
  intro α
  have u := (h α).add (Complex.continuous_ofReal.continuousAt.tendsto.comp (he.const_mul a))
  simpa [Function.comp_def, X.unit, tm] using u

theorem Matches.limit (h : Matches X i a c) {e : ℝ}
    (he : Tendsto (fun j => energy tr i (c j)) atTop (𝓝 e)) :
    Tendsto (fun j => X.charge i (c j)) atTop (𝓝 (a * e)) := by
  have l (α : Fin 2) : Tendsto (fun j => (∑ ν, X.entry i (c j) α ν).re)
      atTop (𝓝 (-(a * e))) := by
    have row := (Complex.continuous_re.continuousAt.tendsto.comp (h α)).sub (he.const_mul a)
    simpa [Function.comp_def] using row
  have z := ((l 0).add (l 1)).neg.div_const 2
  have e₂ : - (-(a * e) + -(a * e)) / 2 = a * e := by ring
  rw [e₂] at z
  simpa only [Box.charge,Fin.sum_univ_two,Complex.add_re] using z

/-- In taking the cutoff limit all scalar sign errors disappear. The
factor 49 multiplies only the balance error. -/
theorem recover_sign {e b : ℝ} (P : Panel X i) (ha : 0 < a) (hc : StrictMono c)
    (lim : Tendsto (fun j => X.charge i (c j)) atTop (𝓝 (a * e)))
    (rp : P.Positive)
    (good : ∃ᶠ j in atTop, Balance (P.matrix (c j)) (X.charge i (c j)) (a * b)) :
    -e ≤ 49 * b := by
  apply (mul_le_mul_iff_of_pos_left ha).mp
  by_contra! bad
  let ε := (a * (-e) - a * (49 * b)) / 2
  have pe : 0 < ε := half_pos (sub_pos.mpr bad)
  have above := lim.eventually_lt_const (show a * e < a * e + ε by linarith)
  have low := hc.tendsto_atTop.eventually (Panel.Positive.bound P rp pe)
  obtain ⟨j, hj, h₁, h₂⟩ := (good.and_eventually (above.and low)).exists
  have v := (abs_le.mp hj.recover).2
  change X.charge i (c j) < a * e + ε at h₁
  change -ε ≤ read (P.matrix (c j)) at h₂
  dsimp [ε] at h₁ h₂
  linarith only [h₁,h₂,v]

end Charge

variable {fam : CouplingFamily} {S : Disk fam}

/-- Both bounds concern the actual lattice. A positive ratio floor
is fixed within one extraction and can be arbitrarily small. -/
def Floors (S : Disk fam) (x : ℝ) (i : ℕ) (c : ℕ → ℕ) (K : ℝ) : Prop :=
  ∃ q > 0, ∀ᶠ j in atTop,
    Real.exp (-(S.L i ^ 4 * K)) ≤ Real.exp (-S.w x i (c j)) * ZA fam x i (c j) ∧
      q ≤ ratio ((fam.tr x).size i (c j)) ((fam.tr x).β i (c j))

theorem floors {x H r e K : ℝ} {i : ℕ} {c : ℕ → ℕ}
    (h : LimitsAt S x i c H r e) (lt : H < K) : Floors S x i c K := by
  have l : Real.exp (-(S.L i ^ 4 * K)) < Real.exp (-(S.L i ^ 4 * H)) :=
    Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left lt (EnergyGrid.volume S i)))
  refine ⟨r / 2, half_pos h.pos, ?_⟩
  filter_upwards [h.vacuum.eventually_const_lt l, h.ratio.eventually_const_lt
    (half_lt_self h.pos)] with j a b
  exact ⟨a.le,b.le⟩

/-- A fixed-cell cost for the eight separated entries, relative to
the Ward coefficient. The constant is chosen before all periods,
couplings, ratio floors and cutoff selections. -/
def Small (S : Disk fam) : Prop :=
  ∀ η > 0, ∃ C > 0, ∀ (K : ℝ) i, ∀ x ∈ Ioo fam.lo fam.hi,
    ∀ c, StrictMono c → Floors S x i c K →
      ∃ (d : ℕ → ℕ) (_ : StrictMono d) (X : Box (fam.tr x)) (a : ℝ), 0 < a ∧
        Matches X i a (c ∘ d) ∧
        ∃ᶠ j in atTop, ∀ α ν, ‖X.entry i (c (d j)) α ν‖ ≤ a * (C * Real.exp (η * K))

/-- A single panel per extraction. No positivity of a finite-cutoff
matrix, monotonicity in time, or Hamiltonian estimate occurs here. -/
def Witness (tr : Trajectory) (i : ℕ) (c : ℕ → ℕ) (ε : ℝ) : Prop :=
  ∃ (d : ℕ → ℕ) (_ : StrictMono d) (X : Box tr) (a : ℝ) (P : Panel X i),
    0 < a ∧ Matches X i a (c ∘ d) ∧ P.Positive ∧
      ∃ᶠ j in atTop, Balance (P.matrix (c (d j))) (X.charge i (c (d j))) (a * ε)

def Large (S : Disk fam) : Prop :=
  ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ Ioo fam.lo fam.hi,
    ∀ c, StrictMono c → Floors S x i c K → Witness (fam.tr x) i c ε

/-- Two approximation errors on the same cutoffs. The continuous
functions and the smearing law are fixed before that last extraction. -/
def ModelAt (tr : Trajectory) (i : ℕ) (c : ℕ → ℕ) (n C : ℝ) : Prop :=
  ∃ (d : ℕ → ℕ) (_ : StrictMono d) (X : Box tr) (a : ℝ) (P : Panel X i)
      (f : ℝ) (Z : Flow n (a * C) f) (I : Mean),
    0 < a ∧ Matches X i a (c ∘ d) ∧ P.Positive ∧
      ∃ᶠ j in atTop, |f - X.charge i (c (d j))| ≤ a * C / n ∧
        ∀ u v, |P.matrix (c (d j)) u v - I.avg (Z.sample u v)| ≤ a * C / n

/-- The constant may be chosen after all the periods, couplings,
positive floors and cutoff sequences. At each requested spatial
scale even one eligible period from that sequence suffices. -/
def Cylinders (S : Disk fam) : Prop :=
  ∀ (K : ℝ) (p : ℕ → ℕ), StrictMono p → ∀ (x : ℕ → ℝ) (c : ℕ → ℕ → ℕ),
    (∀ j, x j ∈ Ioo fam.lo fam.hi ∧ StrictMono (c j) ∧ Floors S (x j) (p j) (c j) K) →
      ∃ C ≥ 0, ∀ n : ℝ, 2 ≤ n → ∃ j, ModelAt (fam.tr (x j)) (p j) (c j) n C

theorem Balance.transfer {M : Table} {f f' b t d : ℝ} (h : Balance M f b)
    (e : |f - f'| ≤ t) (hd : b + t ≤ d) : Balance M f' d := by
  obtain ⟨u,v,p,q,r,h⟩ := h
  refine ⟨u,v,p,q,r,fun j k => ?_⟩
  have id : M j k - quad f' u v p q r j k = (M j k - quad f u v p q r j k) + (f - f') := by
    unfold quad
    ring
  rw [id]
  exact (abs_add_le _ _).trans ((add_le_add (h j k) e).trans hd)

theorem ModelAt.witness {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ} {n C ε : ℝ}
    (h : ModelAt tr i c n C) (price : 1732 * C / n ≤ ε) : Witness tr i c ε := by
  obtain ⟨d,hd,X,a,P,f,Z,I,ha,cal,rp,fit⟩ := h
  refine ⟨d,hd,X,a,P,ha,cal,rp,fit.mono fun j t => ?_⟩
  refine (Z.balance I t.2).transfer t.1 ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left price ha.le)

theorem Cylinders.large (h : Cylinders S) : Large S := by
  intro K ε hε
  by_contra no
  obtain ⟨p,hp,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp no)
  have chooseBad (j : ℕ) : ∃ x c, (x ∈ Ioo fam.lo fam.hi ∧ StrictMono c ∧ Floors S x (p j) c K) ∧
      ¬ Witness (fam.tr x) (p j) c ε := by
    have b := bad j
    push_neg at b
    obtain ⟨x,hx,c,hc,lo,w⟩ := b
    exact ⟨x,c,⟨hx,hc,lo⟩,w⟩
  choose x c t using chooseBad
  obtain ⟨C,_,b⟩ := h K p hp x c (fun j => (t j).1)
  let n := max 2 (1732 * C / ε)
  have hn : 2 ≤ n := le_max_left _ _
  have hn' : 1732 * C / ε ≤ n := le_max_right _ _
  have price : 1732 * C / n ≤ ε := by
    rw [div_le_iff₀ (by linarith : 0 < n), mul_comm ε]
    exact (div_le_iff₀ hε).mp hn'
  obtain ⟨j,u⟩ := b n hn
  exact (t j).2 (u.witness price)

theorem Small.growth (t : Small S) : EnergyGrowth S := by
  intro η hη
  obtain ⟨C,_,b⟩ := t η hη
  refine ⟨4 * C * Real.exp η, fun i x hx c hc H r e u => ?_⟩
  obtain ⟨d, hd, X, a, ha, eq, good⟩ :=
    b (H+1) i x hx c hc (floors u (by linarith))
  have lim := eq.limit (e := e) (u.energy.comp hd.tendsto_atTop)
  have price : |a * e| ≤ 4 * (a * (C * Real.exp (η * (H+1)))) :=
    le_of_tendsto_of_frequently lim.abs (good.mono fun _ h => charge_bound h)
  rw [abs_mul,abs_of_pos ha,mul_add,mul_one,Real.exp_add] at price
  apply (mul_le_mul_iff_of_pos_left ha).mp
  exact price.trans_eq (by ring)

theorem Large.sign (t : Large S) : EnergyNonneg S := by
  intro K ε hε
  filter_upwards [t (K+1) (ε/49) (by positivity)] with i b
  intro x hx c hc H r e u hH
  obtain ⟨d, hd, X, a, P, ha, eq, rp, good⟩ := b x hx c hc (floors u (by linarith))
  have lim := eq.limit (e := e) (u.energy.comp hd.tendsto_atTop)
  exact (recover_sign (b := ε/49) P ha (hc.comp hd) lim rp good).trans_eq (by ring)

structure Inputs (S : Disk fam) (l K : ℕ) (C : ℝ) : Prop where
  bound : PartitionBound S
  point : OnePoint S
  small : LatticeOpen.SmallEach S (l*K)
  coupling : CouplingRate S
  shift : LatticeOpen.ShiftBounds fam l K C
  twist : EnergyGrid.Twist S
  cost : Small S
  current : Cylinders S

theorem Inputs.grid {l K : ℕ} {C : ℝ} {W : ℕ → ℕ → ℂ → ℂ}
    (h : Inputs S l K C) (form : Formulas S W) (hol : PartitionHolomorphic)
    (flux : FluxNonneg) : EnergyGrid.Local S l K C := by
  have size := partitionSize form hol h.coupling h.bound
  exact ⟨h.bound,h.point,h.small,h.coupling,h.shift,
    (EnergyGrid.tests_iff size h.coupling flux).mpr
      ⟨(EnergyGrid.twist_iff size h.coupling).mp h.twist,h.cost.growth,h.current.large.sign⟩⟩

end SectorGap.FluxTest

#print axioms SectorGap.FluxTest.of_diagonal
#print axioms SectorGap.FluxTest.Matches.limit
#print axioms SectorGap.FluxTest.recover_sign
#print axioms SectorGap.FluxTest.floors
#print axioms SectorGap.FluxTest.Balance.transfer
#print axioms SectorGap.FluxTest.ModelAt.witness
#print axioms SectorGap.FluxTest.Cylinders.large
#print axioms SectorGap.FluxTest.Small.growth
#print axioms SectorGap.FluxTest.Large.sign
#print axioms SectorGap.FluxTest.Inputs.grid
