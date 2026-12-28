import XuGap.IntermediateLegs

/-!
# Weak convergence of the actual intermediate commutators

At fixed spatial radius the commutator of the compact charge and the
point field is evaluated on the energy-smooth domain. The intervals
exhaust the intermediate spectral variable in every smooth seminorm.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable (i : TripleIndex → ι) (j : HookIdx) (p : TripleIndex) {a b d r e : ℝ}

def ContinuumSector.lowBracket (b d r : ℝ) :=
  let A := X.boundedCharge i j b d r
  let B := X.pointLeg i p b d
  commutator A A B B

def ContinuumSector.highBracket (a b d r : ℝ) :=
  let A := X.highCharge i j a b d r
  let B := X.highLeg i p a b d
  commutator A A B B

theorem ContinuumSector.low_bracket_entry (hd : 0 ≤ d) (h : d ≤ b) (hr : 0 < r)
    (u v : H) :
    ⟪u,X.lowBracket i j p b d r v⟫_ℂ =
      Complex.I * (X.legEntry i j p b d r u v - conj (X.legEntry i j p b d r v u)) := by
  unfold lowBracket
  rw [pair_commutator,X.low_entry i j p hd h hr,X.low_entry i j p hd h hr]

theorem ContinuumSector.bracket_increment (hd : 0 ≤ d) (h : d ≤ a) (ha : a ≤ b)
    (hr : 0 < r) : X.highBracket i j p a b d r =
      X.lowBracket i j p b d r - X.lowBracket i j p a d r := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  unfold highBracket
  rw [pair_commutator,X.high_entry i j p hd h ha hr,X.high_entry i j p hd h ha hr,
    ContinuousLinearMap.sub_apply,inner_sub_right,X.low_bracket_entry i j p hd
      (h.trans ha) hr,X.low_bracket_entry i j p hd h hr,map_sub]
  ring

def ContinuumSector.bracketPieces (e b d r : ℝ) (n : ℕ) :=
  X.highBracket i j p (slabEdge e b n) (2^(n+1)*e) d r

theorem ContinuumSector.bracket_sum (hd : 0 ≤ d) (h : d < b) (hb : b ≤ e)
    (hr : 0 < r) (n : ℕ) :
    X.lowBracket i j p b d r + ∑ k ∈ Finset.range n, X.bracketPieces i j p e b d r k =
      X.lowBracket i j p (slabEdge e b n) d r := by
  induction n with
  | zero => simp [slabEdge]
  | succ n ih =>
    obtain ⟨ha,ht,_⟩ := slabEdge_range hd h hb n
    rw [Finset.sum_range_succ,← add_assoc,ih,bracketPieces,
      X.bracket_increment i j p hd ha ht hr,slabEdge_succ]
    abel

theorem ContinuumSector.leg_limit {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (d r : ℝ) (u v : H) :
    Tendsto (fun n => X.legEntry i j p (a n) d r u v) atTop
      (𝓝 ((X.fields.form (i p)).read 0
        (X.fields.localCharge i j r ((S.input d).includeBand u))
        ((S.input d).includeBand v))) := by
  let F := X.fields.form (i p)
  let w := X.fields.localCharge i j r ((S.input d).includeBand u)
  let z := (S.input d).includeBand v
  have hz : Tendsto (fun _ : ℕ => S.resolution.pieces.p (F.m+2) (z-z)) atTop (𝓝 0) := by
    simp only [sub_self,map_zero]
    exact tendsto_const_nhds
  obtain ⟨δ,ht,h⟩ := F.approximate (S.smooth_limit ha (F.m+2) w) hz
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => h n 0) ht

theorem ContinuumSector.bracket_limit (W : StressSystem X.fields i)
    (hi : ∀ q, X.fields.conjugate (i q) = i q) (hd : 0 ≤ d) (h : d < b) (hb : b ≤ e)
    (hr : 1 < r) (u v : H) :
    Tendsto (fun n => ⟪u,X.lowBracket i j p (slabEdge e b n) d r v⟫_ℂ)
      atTop (𝓝 ⟪u,X.tensorGrad i (j,p) d v⟫_ℂ) := by
  have he := (hd.trans_lt h).trans_le hb
  have ha := slabEdge_tendsto he b
  have ht := ((X.leg_limit i j p ha d r u v).sub
    (continuous_star.continuousAt.tendsto.comp (X.leg_limit i j p ha d r v u))).const_mul
      Complex.I
  have hstar := X.fields.adjoint (i p) 0 ((S.input d).includeBand u)
    (X.fields.localCharge i j r ((S.input d).includeBand v))
  rw [hi] at hstar
  rw [X.gradient_entry i j p hd,X.point_ward i W hi _ hr j,hstar]
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  exact (X.low_bracket_entry i j p hd (slabEdge_range hd h hb n).1
    (zero_lt_one.trans hr) u v).symm

#print axioms XuGap.ContinuumSector.low_bracket_entry
#print axioms XuGap.ContinuumSector.bracket_increment
#print axioms XuGap.ContinuumSector.bracket_sum
#print axioms XuGap.ContinuumSector.leg_limit
#print axioms XuGap.ContinuumSector.bracket_limit

end XuGap
