import ActualFreeWords432

/-! Exact partition reduction for the literal calibration roster.
Original Short Thm2 sums partitions with all blocks of size at least
two. In the four-slot rows the only odd labels are positions 0,1,
so mixed odd/even pair blocks vanish and every surviving sign is +. -/
namespace ChargeCalibration
open LatticeGap GoT XuGap.ActualFiniteSU2OverlapU01 Filter Topology
open scoped BigOperators
noncomputable section

abbrev ScalarRow := Finset ℕ → ℂ

def partitionTwo (s : ScalarRow) : ℂ := s {0,1}
def partitionFour (s : ScalarRow) : ℂ :=
  s {0,1,2,3} + s {0,1} * s {2,3} +
    s {0,2} * s {1,3} + s {0,3} * s {1,2}

theorem partitionFour_parity (s : ScalarRow)
    (h02 : s {0,2}=0) (h03 : s {0,3}=0) :
    partitionFour s = s {0,1,2,3} + s {0,1} * s {2,3} := by
  simp [partitionFour,h02,h03]

/-- The only two lengths in the literal seven-row template. -/
def actualPartitionWord (s : CalibrationWord → ScalarRow) (w : CalibrationWord) : ℂ :=
  if w.length=2 then partitionTwo (s w)
  else s w {0,1,2,3} + s w {0,1} * s w {2,3}

def CalibrationTag.odd : CalibrationTag → Bool
  | .current _ _ _ => true
  | _ => false

def oddSubset (w : CalibrationWord) (B : Finset ℕ) : Prop :=
  Odd ((B.filter fun i => (w[i]?.map fun s => s.tag.odd).getD false).card)

/-- The scalar extraction table comes from the original Products
recursion of the same actual normalized words, along the very same
selected cutoff history. Its native construction is not presumed. -/
structure ActualScalarLimits (c : ℕ → ℕ) where
  terminal : ℕ → CalibrationWord → ScalarRow
  scalar : CalibrationWord → ScalarRow
  limit : ∀ r (j : Fin (readTemplate r).n) B,
    Tendsto (fun n => terminal (c n) ((readTemplate r).word j) B) atTop
      (𝓝 (scalar ((readTemplate r).word j) B))
  nested_odd_zero : ∀ k l ν μ second B,
    oddSubset (nestedWord k l ν μ second) B → scalar (nestedWord k l ν μ second) B = 0

def nestedReadKind : CurrentKind → CurrentKind → ReadKind
  | .S,.S => .SS
  | .S,.T => .ST
  | .T,.S => .TS
  | .T,.T => .TT

theorem nestedReadKind_template (k l : CurrentKind) :
    readTemplate (nestedReadKind k l) = nestedTemplate k l := by
  cases k <;> cases l <;> rfl

theorem nested_in_roster (k l : CurrentKind) (ν μ : Fin 4) (second : Bool) :
    ∃ r (j : Fin (readTemplate r).n), (readTemplate r).word j = nestedWord k l ν μ second := by
  refine ⟨nestedReadKind k l,?_⟩
  rw [nestedReadKind_template]
  let t : NestedIndex := (ν,μ,if second then 1 else 0)
  let j : Fin (nestedTemplate k l).n := (Fintype.equivFin NestedIndex) t
  refine ⟨j,?_⟩
  cases second <;> simp [j,t,nestedTemplate,nestedAt]

/-- Terminal actual q-reference stencils, with literal profiles, for
each of the calibration words. Products' original scalar extraction
acts on this list, never on re-fitted row labels. -/
def actualScalarInput (tr : Trajectory) (N q : ℕ) (C : ActualMinColumns)
    (t h : ℝ) (profiles : CalibrationProfile → Test) (w : CalibrationWord) :
    List (Raw × Test) :=
  w.map (fun s => (qRefTag C q (N-q) (tr.a N) (tr.a q) t h s.tag, profiles s.profile))

/-- Original Products scalar ledger: actual scalar extraction at each
root of each step s+1→s. The operator scalarAtRoot is the unregistered
RG source, acting on the actual terminal stencils and all their
specified label subsets. -/
structure ActualScalarExtraction (tr : Trajectory) (i q : ℕ) (c : ℕ → ℕ)
    (columns : ℕ → ActualMinColumns) (t h : ℕ → ℝ)
    (profiles : CalibrationProfile → Test) where
  scalarAtRoot : ∀ N s : ℕ, List (Raw × Test) → Finset ℕ →
    Site (tr.size i s) → ℂ
  odd_root : ∀ N s w B root, oddSubset w B →
    scalarAtRoot N s (actualScalarInput tr N q (columns N) (t N) (h N) profiles w) B root = 0

def ActualScalarExtraction.terminal {tr : Trajectory} {i q : ℕ} {c : ℕ → ℕ}
    {columns : ℕ → ActualMinColumns} {t h : ℕ → ℝ} {profiles : CalibrationProfile → Test}
    (A : ActualScalarExtraction tr i q c columns t h profiles)
    (N : ℕ) (w : CalibrationWord) (B : Finset ℕ) : ℂ :=
  if B ⊆ Finset.range w.length then
    ∑ s ∈ Finset.range N, ∑ root : Site (tr.size i s),
      A.scalarAtRoot N s (actualScalarInput tr N q (columns N) (t N) (h N) profiles w) B root
  else 0

theorem ActualScalarExtraction.terminal_odd_zero {tr : Trajectory} {i q : ℕ} {c : ℕ → ℕ}
    {columns : ℕ → ActualMinColumns} {t h : ℕ → ℝ} {profiles : CalibrationProfile → Test}
    (A : ActualScalarExtraction tr i q c columns t h profiles)
    (N : ℕ) (w : CalibrationWord) (B : Finset ℕ) (ho : oddSubset w B) :
    A.terminal N w B = 0 := by
  unfold ActualScalarExtraction.terminal
  split <;> simp [A.odd_root _ _ _ _ _ ho]

/-- Compactness at all fixed word subsets supplies these scalar
limits. The sums of root coefficients have already been taken at
each cutoff, so no exchange of an infinite level sum and limit. -/
structure ActualScalarConvergence {tr : Trajectory} {i q : ℕ} {c : ℕ → ℕ}
    {columns : ℕ → ActualMinColumns} {t h : ℕ → ℝ} {profiles : CalibrationProfile → Test}
    (A : ActualScalarExtraction tr i q c columns t h profiles) where
  scalar : CalibrationWord → ScalarRow
  limit : ∀ r (j : Fin (readTemplate r).n) B,
    Tendsto (fun n => A.terminal (c n) ((readTemplate r).word j) B)
      atTop (𝓝 (scalar ((readTemplate r).word j) B))

def ActualScalarConvergence.toLimits {tr : Trajectory} {i q : ℕ} {c : ℕ → ℕ}
    {columns : ℕ → ActualMinColumns} {t h : ℕ → ℝ} {profiles : CalibrationProfile → Test}
    {A : ActualScalarExtraction tr i q c columns t h profiles}
    (H : ActualScalarConvergence A) : ActualScalarLimits c where
  terminal := A.terminal
  scalar := H.scalar
  limit := H.limit
  nested_odd_zero := by
    intro k l ν μ second B ho
    let w := nestedWord k l ν μ second
    obtain ⟨r,j,hw⟩ := nested_in_roster k l ν μ second
    have hl := H.limit r j B
    rw [hw] at hl
    have hz : Tendsto (fun n => A.terminal (c n) w B) atTop (𝓝 0) := by
      simpa only [A.terminal_odd_zero _ _ _ ho] using
        (tendsto_const_nhds (x := (0:ℂ)) (f := atTop (α := ℕ)))
    exact tendsto_nhds_unique hl hz

theorem terminal_partition_tendsto {c : ℕ → ℕ} (P : ActualScalarLimits c)
    (r : ReadKind) (j : Fin (readTemplate r).n) :
    Tendsto (fun n => actualPartitionWord (P.terminal (c n)) ((readTemplate r).word j))
      atTop (𝓝 (actualPartitionWord P.scalar ((readTemplate r).word j))) := by
  unfold actualPartitionWord
  split
  · exact P.limit r j {0,1}
  · exact (P.limit r j {0,1,2,3}).add ((P.limit r j {0,1}).mul (P.limit r j {2,3}))

/-- The mixed pair scalar blocks in the exact nested roster are odd
(one current, one bilinear). This is independent of the chosen
component and outer cutoff. -/
theorem nested_mixed_odd (k l : CurrentKind) (ν μ : Fin 4) (second : Bool) :
    oddSubset (nestedWord k l ν μ second) {0,2} ∧
    oddSubset (nestedWord k l ν μ second) {0,3} := by
  simp [oddSubset,nestedWord,CalibrationTag.odd] <;> decide

theorem nestedPartition_literal {c : ℕ → ℕ} (P : ActualScalarLimits c)
    (k l : CurrentKind) (ν μ : Fin 4) (second : Bool) :
    actualPartitionWord P.scalar (nestedWord k l ν μ second) =
      partitionFour (P.scalar (nestedWord k l ν μ second)) := by
  have h := nested_mixed_odd k l ν μ second
  rw [partitionFour_parity _ (P.nested_odd_zero k l ν μ second _ h.1) (P.nested_odd_zero k l ν μ second _ h.2)]
  simp [actualPartitionWord,nestedWord]

theorem divergencePartition_literal (s : CalibrationWord → ScalarRow)
    (k : CurrentKind) (μ : Fin 4) :
    actualPartitionWord s (divergenceWord k μ) = partitionTwo (s (divergenceWord k μ)) := by
  simp [actualPartitionWord,divergenceWord]

theorem zPartition_literal (s : CalibrationWord → ScalarRow) (μ : Fin 4) :
    actualPartitionWord s (zWord μ) = partitionTwo (s (zWord μ)) := by
  simp [actualPartitionWord,zWord]

/-- Original (19),(20), Short scalar-vs-free kernel lemma, and the
uniform subpower estimate applied to the same actual scalar table.
No independently chosen partition column or Wick value is allowed. -/
structure ActualScalarPanel {c : ℕ → ℕ} (P : ActualScalarLimits c)
    (F : ActualFreeCalibration) (p : Frame) (L : ℝ) (q : ℕ) (W C₀ ε : ℝ)
    (observed : CalibrationWord → ℂ) where
  price remainder : (r : ReadKind) → Fin (readTemplate r).n → ℝ
  bounds : ∀ r, Estimates (templateExpansion r observed (actualPartitionWord P.scalar)
      (freeWordRead (F.base.read 1)) (price r) (remainder r)) (rowScale r p) L q W C₀ ε

/-- Register the physical panel only after the actual same-table
quantitative estimates and exact free identities are provided. -/
def rawPanel_of_actual_scalars {c : ℕ → ℕ} {P : ActualScalarLimits c}
    {F : ActualFreeCalibration} (H : LiteralFreeFluxRows F) {p : Frame}
    {L W C₀ ε : ℝ} {q : ℕ} {observed : CalibrationWord → ℂ}
    (A : ActualScalarPanel P F p L q W C₀ ε observed) :
    ActualRawPanel p F.reference L q W C₀ ε where
  observed := observed
  partition := actualPartitionWord P.scalar
  wick := freeWordRead (F.base.read 1)
  price := A.price
  remainder := A.remainder
  free := freeValues_of_literal_rows F H
  bounds := A.bounds

end
end ChargeCalibration

#print axioms ChargeCalibration.partitionFour_parity
#print axioms ChargeCalibration.terminal_partition_tendsto
#print axioms ChargeCalibration.rawPanel_of_actual_scalars
