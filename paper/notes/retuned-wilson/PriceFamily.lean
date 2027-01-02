import PriceRetune
import PriceQuarter
import PriceCourse
import Paper.Flow
import Paper.Step10

/-! # One trajectory per cutoff for every fixed retained scale -/
set_option autoImplicit false
set_option synthInstance.maxSize 24000
set_option maxRecDepth 7500
set_option maxHeartbeats 1800000
noncomputable section
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.RG
open YM.CF.Cube YM.CF.Skye YM.CF.Scree YM.CF.Tulip YM.CF.Ione
open YM.CF.Py YM.CF.Py.Rate YM.CF.Vale YM.CF.Vale.Grace
open YM.CF.Thera YM.CF.Paige YM.CF.Spire YM.CF.Peaks YM.CF.Dial YM.Tree
open Cascade
open YM.Push.SectorMeasure (Chi)
open YM.CF.VolumeRate YM.CF.Fock YM.Tree
open Filter MeasureTheory ConnectedCutoff YM.CF.Py.Rate.LocalLimit YM.CF.Cloak
open scoped Matrix.Norms.L2Operator ContDiff Topology
attribute [local instance] opCStarAlgebra

/-- The period threshold, month and cape are fixed before choosing
the depth. Expose the actual sharp branch instead of forgetting it when
turning the solution into a history. -/
theorem price_sharp_family (P : Setting) :
    ∃ (x₀ : ℝ) (E : Set ℝ), E.Countable ∧ P.genesis ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → x ∉ E → 0 < x ∧
      ∃ (T : Month x 1 6 2 P.N0 P.V P.W) (m₀ : ℕ),
      ∀ M : ℕ+, m₀ ≤ M.val →
      ∃ (ht : T.q ≤ (M*P.M).val) (S : Cape (M*P.M) P.block P.R.L),
      ∀ k : ℕ, (Actual T ht S (commonQ P.R P.block (M*P.M)) k).Bon
        P.J Chi.canonical P.h P.δ P.delay := by
  obtain ⟨E,hE⟩ := tone_countable P.R.L
  obtain ⟨z,M₁,hz,hm⟩ := grant_music P.V P.W
  have hu := usable P.V P.W P.J (N0:=P.N0) (D:=P.δ) (d0:=P.delay)
    P.app.post P.app.earns @hm
  obtain ⟨y,hy⟩ := eventually_atTop.mp hu
  refine ⟨max (max y E) P.genesis,_,hE,le_max_right _ _,fun x hx hn => ?_⟩
  have t : Toned P.R.L x := by
    by_contra h
    exact hn ⟨((le_max_right _ _).trans (le_max_left _ _)).trans hx,h⟩
  obtain ⟨T,w⟩ := hy x (((le_max_left _ _).trans (le_max_left _ _)).trans hx) t
  refine ⟨zero_lt_one.trans_le (w.walk.prices _ le_rfl).grade,
    T,T.q+P.J.h+61,fun M hM => ?_⟩
  have big : M.val ≤ (M*P.M).val := Nat.le_mul_of_pos_right _ P.M.property
  have ht : T.q ≤ (M*P.M).val := by omega
  have hl : 61 ≤ (M*P.M).val := by omega
  obtain ⟨S,hS⟩ := cape_exists (V:=P.V) (W:=P.W) (J:=P.J) (q:=Chi.canonical)
    (B:=P.block) (m:=M) (by omega)
  have small := w.native (M*P.M) ht
  have freq (i : ℕ) :
      Frequency P.R.L (cell (M*P.M) P.block P.R.L i) (commonQ P.R P.block (M*P.M) i) := by
    have hf := commonFreq (R:=P.R) (B:=P.block) (m:=M*P.M) (k:=0) (n:=i) (n':=i) small le_rfl
    have e : rung P.R (M*P.M) 0 = M*P.M := by
      apply Subtype.ext
      change (M*P.M).val*(P.R.L^0).val=_
      simp only [PNat.pow_coe,pow_zero]
      exact Nat.mul_one _
    rwa [e] at hf
  exact ⟨ht,S,fun k => actual_can (h:=P.h) (ht:=ht) w hS hl freq k⟩

/-- One pair of solutions at each depth, chosen before j and ε.
The inverse coupling in the Wilson integral includes the fixed shift.
The bound on the difference of the fields is uniform on the orbit. -/
theorem price_family (P : Setting) {w : SU2 → ℝ}
    (hw : IsCutoff w) (hs : ∀ g : SU2, P.J.k < size g → w g = 0) :
    ∃ (x₀ : ℝ) (E : Set ℝ), E.Countable ∧ P.genesis ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → x ∉ E →
      ∃ (d : ℝ) (f r : ℝ → ℝ), matchedShift w d ∧
      ∃ (T : Month x 1 6 2 P.N0 P.V P.W) (m₀ k₀ : ℕ),
      ∀ M : ℕ+, m₀ ≤ M.val →
      ∃ (ht : T.q ≤ (M*P.M).val) (S : Cape (M*P.M) P.block P.R.L),
      let k := fun i : ℕ => k₀+i+1
      let A := fun i => Actual T ht S (commonQ P.R P.block (M*P.M)) (k i)
      let Y := fun i => priceBranch (A i) f r
      (∀ i, (A i).Bon P.J Chi.canonical P.h P.δ P.delay ∧
        (Y i).Bon P.J Chi.canonical P.h P.δ P.delay) ∧
      ∃ b b' : ∀ i : ℕ, Bet (k i),
        (∀ i, Branch.Solved P.P (A i) 0 (b i) ∧ Branch.Solved P.P (Y i) 0 (b' i) ∧
          (b i).read 0 = (x:ℂ) ∧ (b' i).read 0 = (x:ℂ)) ∧
        Tendsto (fun i => ((b' i).read (k i)).re - d) atTop atTop ∧
        Tendsto (fun i => ∑ j ∈ Finset.range (k i+1), |((b i).read j).re -
          ((b' i).read j).re|) atTop (𝓝 0) ∧
        Tendsto (fun i => ((b i).read (k i)).re - (((b' i).read (k i)).re - d))
          atTop (𝓝 d) ∧
        Tendsto (fun i => ((b i).read (k i)).re/4 - (((b' i).read (k i)).re - d)/4)
          atTop (𝓝 (d/4)) ∧
        (∀ i,
          let u := ((b' i).read (k i)).re
          let G := (Y i).gram P.P (b' i)
          let L := mesh (M*P.M) P.R.L (k i)
          let n := cell (M*P.M) P.block P.R.L (k i)
          let c := (Real.exp (u-d) * w 1) ^ Fintype.card (WilsonStartup.Cell (Domain L P.block))
          ∀ j ≤ k i,
            (c : ℂ) * partitionZ (G j) P.U (S j) =
              latticeIntegral (N:=n) (u-d) w (fun _ => 1) / massIntegral n ∧
            partitionZ (G j) P.U (S j) ≠ 0 ∧
            ∀ O : GaugeField (Domain L P.block) → Grassmann n, Tame O →
              orbitValue (priceMark L P.block O (denZ (G (k i)) P.U (S (k i)))) /
                partitionZ (G j) P.U (S j) = expectation (u-d) w O) ∧
        ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ i : ℕ in atTop,
          let Z := (A i).gram P.P (b i) j
          let Z' := (Y i).gram P.P (b' i) j
          |Z.beta - Z'.beta| ≤ ε ∧
          (∀ y, ‖field P.U Z (S j) y - field P.U Z' (S j) y‖ ≤ ε) ∧
          ‖compensated P.U Z (S j) - compensated P.U Z' (S j)‖ ≤ ε := by
  obtain ⟨x₀,E,hE,h₀,hA⟩ := price_sharp_family P
  refine ⟨x₀,E,hE,h₀,fun x hx hn => ?_⟩
  obtain ⟨hp,T,m₀,hm⟩ := hA x hx hn
  obtain ⟨d,f,r,hd,hr⟩ := price_retuned P.H P.height hp P.direct hw hs
  obtain ⟨k₀,hk⟩ := eventually_atTop.mp hr
  refine ⟨d,f,r,hd,T,m₀,k₀,fun M hM => ?_⟩
  obtain ⟨ht,S,hbon⟩ := hm M hM
  let k := fun i : ℕ => k₀+i+1
  let A := fun i => Actual T ht S (commonQ P.R P.block (M*P.M)) (k i)
  let Y := fun i => priceBranch (A i) f r
  have g (i : ℕ) := hk (k₀+i) (Nat.le_add_right _ _) (M*P.M) (A i) (hbon (k i))
  choose b hb using fun i : ℕ => Branch.existsSolve P.H (hbon (k i)) (z:=0) (by
    rw [abs_zero]
    exact Branch.Rx_pos ((hbon (k i)).prices _ le_rfl).grade)
  choose b' hb' using fun i : ℕ => (g i).2
  have h∞ : Tendsto k atTop atTop := tendsto_atTop_mono
    (show (fun i : ℕ => i) ≤ k from fun i => by dsimp [k]; omega) tendsto_id
  have hD : Tendsto (fun j => (3/20:ℝ) * P.δ (hat P.R.L x j)) atTop (𝓝 0) := by
    have hd' := ((P.withCoupling x (h₀.trans hx)).error_zero).const_mul (3/20:ℝ)
    rw [mul_zero] at hd'
    exact hd'
  let c := fun i j => ((b i).read j).re
  let c' := fun i j => ((b' i).read j).re
  have hpath : Tendsto (fun i => ∑ j ∈ Finset.range (k i+1), |c i j - c' i j|)
      atTop (𝓝 0) := by
    refine price_path_limit hD h∞ (fun i j => c i j - c' i j) ?_ ?_
    · intro i
      dsimp only [c,c']
      rw [Branch.Bon.anchor (hb i),Branch.Bon.anchor (hb' i).1,sub_self]
    · intro i j hj
      have ht' := price_quarter_sharp_top (A:=A i) P.H (fun _ => rfl)
        (g i).1 (b i) (hb' i).1
      have hrate := (price_quarter_run P.H (hbon (k i)) (g i).1 (hb i) (hb' i).1
        (by norm_num : 0 ≤ (1/1000:ℝ)) ht').2 j hj
      exact hrate.trans_eq (by ring)
  obtain ⟨hshift,hphysical⟩ := price_wilson_limit (k:=k) c c' d hpath
  refine ⟨ht,S,(fun i => ⟨hbon (k i),(g i).1⟩),b,b',?_,?_,hpath,hshift,hphysical,?_,?_⟩
  · intro i
    exact ⟨hb i,(hb' i).1,by simpa using Branch.Bon.anchor (hb i),(hb' i).2.1⟩
  · have h := (price_depth_grows P.R hp).comp h∞
    apply tendsto_atTop.2
    intro B
    filter_upwards [h.eventually_ge_atTop (2*(B+d))] with i hi
    have h₁ : 2*(B+d) ≤ hat P.R.L x (k i) := hi
    have h₂ : matchedX (hat P.R.L x (k i)) ((b' i).read (k i)).re := (hb' i).2.2.1
    linarith only [h₁,h₂.1]
  · intro i
    obtain ⟨_,_,_,_,hz,hZ,hNZ,hO⟩ := hb' i
    intro u G L n c j hj
    have he : partitionZ (G j) P.U (S j) = partitionZ (G (k i)) P.U (S (k i)) := hz j hj
    rw [he]
    exact ⟨hZ,hNZ,hO⟩
  · intro j ε he
    filter_upwards [h∞.eventually (Branch.limsup P.H P.height (m:=M*P.M) T ε he j)]
      with i hi
    exact hi (A i) (Y i) (b i) (b' i) 0 rfl rfl rfl (hbon (k i)) (g i).1
      (hb i) (hb' i).1

end Paper.Occupied
