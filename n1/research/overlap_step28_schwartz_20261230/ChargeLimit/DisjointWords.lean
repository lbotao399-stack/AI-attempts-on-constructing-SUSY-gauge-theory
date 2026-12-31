import ChargeLimit.SiteSubtraction

/-! Separated words require only the same counterterm as a single
bilinear. The separation condition follows from the support of the
literal test, with no regularity assumption on the gauge field. -/
noncomputable section
open Paper
open scoped SchwartzMap
namespace ChargeLimit.Finite
open Ordered
variable {N : ℕ+} {k : ℕ} {J : Double N →ₗ[ℂ] ℂ}

theorem Parts.collapse (h : Parts J) (hs : Six) (Z : MatrixZ)
    (U : GaugeField (N*2)) (w : Sites N) (hw : (w.map Prod.fst).Nodup) (A : Grassmann N) :
    J (shiftedField N (rawWord Z U w) * physical N A) =
      J (physical N (literal Z U w * A)) := by
  induction w using List.reverseRecOn generalizing A with
  | nil => simp [rawWord,literal]
  | append_singleton w j ih =>
    rw [List.map_append,List.map_singleton,List.nodup_append] at hw
    have hn : j.1 ∉ w.map Prod.fst := fun hj =>
      hw.2.2 j.1 hj j.1 (List.mem_singleton_self _) rfl
    rw [raw_snoc,map_mul (shiftedField N),h.mixed hs (raw_apart Z U w hn),
      literal_snoc,mul_assoc,← map_mul (physical N),ih hw.1,mul_assoc]

theorem Parts.word (h : Parts J) (hs : Six) (Z : MatrixZ)
    (U : GaugeField (N*2)) (w : Sites N) (hw : (w.map Prod.fst).Nodup) :
    J (shiftedField N (rawWord Z U w)) = J (physical N (literal Z U w)) := by
  simpa only [map_one,mul_one] using h.collapse hs Z U w hw 1

def sites (l : Fin k → Paper.Field) (x : Fin k → Lattice N) : Sites N :=
  List.ofFn fun i => (x i,l i)

lemma sites_nodup {x : Fin k → Lattice N} (hx : Function.Injective x)
    (l : Fin k → Paper.Field) : ((sites l x).map Prod.fst).Nodup := by
  rw [sites,List.map_ofFn]
  exact List.nodup_ofFn.mpr hx

lemma sites_literal (Z : MatrixZ) (l : Fin k → Paper.Field)
    (x : Fin k → Lattice N) (U : GaugeField (N*2)) :
    literal Z U (sites l x) = letters Z l x U := by
  rw [literal,sites,List.map_ofFn]
  rfl

lemma ordered_injective {f : 𝓢(Points k,ℂ)} (hf : TimeOrdered f)
    {a : ℝ} {x : Fin k → Lattice N} (hx : f (fun j => position a (x j)) ≠ 0) :
    Function.Injective x := by
  have ht := hf.2 (subset_tsupport _ hx)
  have he (i j : Fin k) (h : i < j) (e : x i = x j) : False := by
    have h' : position a (x j) 3 < position a (x i) 3 := ht i j h
    rw [e] at h'
    exact (lt_irrefl _) h'
  intro i j hij
  exact le_antisymm (le_of_not_gt fun h => he j i h hij.symm)
    (le_of_not_gt fun h => he i j h hij)

end ChargeLimit.Finite
