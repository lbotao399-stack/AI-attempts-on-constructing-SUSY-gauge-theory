import ChargeLimit.OrderedBands
import ChargeLimit.SpectralWaves

/-! One sequence of finite-cutoff letter maps works across all
entries and all arities in the reflected form. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Reflection
open Physical Ordered Tubes GNS Reconstruction
variable {D : Data} {u v : Word} {f : Test}

open Classical in
def waveLetter (n : ℕ) (f : Test) : Test :=
  if hf : HasCompactSupport (⇑f) then waveTest n hf else 0

def waveWord (n : ℕ) (v : Word) : Word := v.map fun e => (e.1,waveLetter n e.2)

lemma waveLetter_eq (n : ℕ) (hf : HasCompactSupport (⇑f)) :
    waveLetter n f = waveTest n hf := by rw [waveLetter,dif_pos hf]

lemma waveLetter_reflect (n : ℕ) (hf : HasCompactSupport (⇑f)) :
    waveLetter n (reflect f) = mirror (waveLetter n f) := by
  rw [waveLetter_eq n (reflect_compact hf),waveTest_reflect,waveLetter_eq n hf]

lemma waveWord_limit (hd : Envelope D) (hv : Bands v) :
    Tendsto (fun n => D.moment (waveWord n v)) atTop (𝓝 (euclideanWord D v)) := by
  let l := fun i => (v.get i).1
  let g := fun i => (v.get i).2
  have hc (i : Fin v.length) : HasCompactSupport (⇑(g i)) := hv.compact _ (List.get_mem v i)
  have he (n : ℕ) : waveWord n v = cutWord l hc n := by
    conv => lhs; rw [← List.ofFn_get v]
    simp only [waveWord,List.map_ofFn,Function.comp_def,cutWord,tuple,l]
    exact congrArg List.ofFn (funext fun i => congrArg (Prod.mk (l i)) (waveLetter_eq n (hc i)))
  simp_rw [he]
  exact wave_limit hd l hc hv.ordered

lemma osEntry_limit (hd : Envelope D) (hu : Bands u) (hv : Bands v) (ha : Apart u v) :
    Tendsto (fun n => entry D.moment (waveWord n u) (waveWord n v)) atTop
      (𝓝 (osEntry D u v)) := by
  induction u generalizing v with
  | nil => exact waveWord_limit hd hv
  | cons e u ih =>
    rcases e with ⟨l,f⟩
    have hf := compact_head hu.compact
    simp only [waveWord,List.map_cons,entry,osEntry]
    apply tendsto_finsetSum
    intro j _
    have h := ih hu.tail (hv.prepend ha hf j) (ha.next hu j)
    simpa only [waveWord,List.map_cons,waveLetter_reflect _ hf] using
      h.const_mul (conjugation l j)

end ChargeLimit.Reflection
