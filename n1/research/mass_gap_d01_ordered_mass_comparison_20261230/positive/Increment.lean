import PositiveMass.Baseline

/-! A positive period-independent increment preserves every running-coupling power. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}
variable {tr' : Trajectory} {S : Renormalization tr'} {W : Schwinger} {v : Vacua}
variable {cap : ℕ → ℝ}

structure Bump (tr : Trajectory) where
  d : ℕ → ℝ
  positive : ∀ N, 0 < d N
  small : admissible tr (fun _ => d)

def Bump.add (e : Bump tr) : Trajectory := by
  refine replaceMass tr (fun i N => tr.m i N + e.d N)
    (fun i N => add_nonneg (tr.m_nonneg i N) (e.positive N).le) ?_
  intro i j
  simpa only [add_div,add_mul,add_zero] using (tr.m_lim i j).add (e.small i j)

theorem Bump.mass (e : Bump tr) (i N : ℕ) : e.add.m i N = tr.m i N + e.d N := rfl

theorem Bump.erase (e : Bump tr) : massless e.add = massless tr := rfl

theorem Bump.pos (e : Bump tr) (i N : ℕ) : 0 < e.add.m i N :=
  add_pos_of_nonneg_of_pos (tr.m_nonneg i N) (e.positive N)

def Bump.fields (e : Bump tr) (R : Renormalization tr) : Renormalization e.add :=
  ⟨R.ren,R.ren_dim,R.ren_bound⟩

theorem start_value (R : Renormalization tr) (i N : ℕ) (w : Word) :
    baseline R i N 0 w = Xi.corrA R i N w := by
  unfold baseline shifted
  rw [add_zero]
  exact value_expect _ _ (raw_good R (mean R) i N w)

theorem end_value (R : Renormalization tr) (e : Bump tr) (i N : ℕ) (w : Word) :
    baseline R i N (e.d N) w = wordVal (e.fields R) (mean R) i N w :=
  value_expect _ _ (raw_good (e.fields R) (mean R) i N w)

theorem one_shift (R : Renormalization tr) (e : Bump tr) (i N : ℕ) (p : Mark) :
    delta (mean (e.fields R)) (mean R) i N p =
      baseline R i N (e.d N) [p] - baseline R i N 0 [p] := by
  obtain ⟨V,f⟩ := p
  rw [start_value,end_value,corrA_eq,wordVal_single (e.fields R) _ (nonzero_vac e.add i N),
    wordVal_single R _ (nonzero_vac tr i N),sub_self,sub_zero]
  rfl

theorem bump_row (e : Bump tr)
    (hs : stable (baseline R i N) n B k η (e.d N)) (hw : w ∈ rows n B k) :
    ‖Xi.corrA (e.fields R) i N w - Xi.corrA R i N w‖ ≤ η := by
  rw [← start_value R]
  refine hs.move hw ?_
  intro K t _ ht he hsub
  simp only [end_value] at hsub ⊢
  rw [corrA_eq]
  refine scalar_change (y := mean (e.fields R)) ht ?_ hsub
  intro p hp
  rw [one_shift]
  exact he p hp

#print axioms PositiveMass.Bump
#print axioms PositiveMass.Bump.add
#print axioms PositiveMass.Bump.mass
#print axioms PositiveMass.Bump.erase
#print axioms PositiveMass.Bump.pos
#print axioms PositiveMass.Bump.fields
#print axioms PositiveMass.start_value
#print axioms PositiveMass.end_value
#print axioms PositiveMass.one_shift
#print axioms PositiveMass.bump_row

end PositiveMass
end
