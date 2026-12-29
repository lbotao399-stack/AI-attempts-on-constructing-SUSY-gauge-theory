import XuGap.ActualNativePhysicalSignMatrix
import XuGap.ActualMagneticGraphClosure
namespace XuGap.ActualNativeStationaryGraph
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
open scoped Matrix BigOperators
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignSize XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualMagneticGraphClosure XuGap.ActualMagneticGraphProjector XuGap.ActualMagneticGraphBound
open XuGap.ActualNativeTorusWeight

def stationaryWeight (n:ℕ) [NeZero n] (c:ℝ) (i j:FullIndex n):ℝ:=torusWeight n c i.1 j.1

theorem native_graphC_bounds (n:ℕ) [NeZero n] (c:ℝ) (hc0:0≤c) (H G:Matrix (FullIndex n) (FullIndex n) ℂ)
    (a g:ℝ) (ha:0≤a) (hg:0≤g)
    (hHr:rowBound (stationaryWeight n c) H a) (hHc:colBound (stationaryWeight n c) H a)
    (hH'r:rowBound (stationaryWeight n c) (1-H) (1+a)) (hH'c:colBound (stationaryWeight n c) (1-H) (1+a))
    (hGr:rowBound (stationaryWeight n c) G g) (hGc:colBound (stationaryWeight n c) G g):
    rowBound (stationaryWeight n c) (graphC H G) ((1+a)*g*a) ∧
    colBound (stationaryWeight n c) (graphC H G) ((1+a)*g*a):=by
  have hw (i j:FullIndex n):0≤stationaryWeight n c i j:=(zero_le_one.trans (torusWeight_ge n c hc0 i.1 j.1))
  have ht (i j k:FullIndex n):stationaryWeight n c i k≤stationaryWeight n c i j*stationaryWeight n c j k:=torusWeight_triangle n c hc0 i.1 j.1 k.1
  have hs (i j:FullIndex n):stationaryWeight n c i j=stationaryWeight n c j i:=torusWeight_symm n c i.1 j.1
  constructor
  · unfold graphC
    have h1:rowBound (stationaryWeight n c) ((1-H)*G) ((1+a)*g):=
      row_mul (stationaryWeight n c) hw ht (1-H) G (1+a) g (by positivity) hg hH'r hGr
    exact row_mul (stationaryWeight n c) hw ht ((1-H)*G) H ((1+a)*g) a (by positivity) ha h1 hHr
  · have hrow:rowBound (stationaryWeight n c) (graphC H G)ᴴ (a*g*(1+a)):=by
      unfold graphC
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
      have ha1:rowBound (stationaryWeight n c) Hᴴ a:=row_adjoint (stationaryWeight n c) hs H a hHc
      have hg1:rowBound (stationaryWeight n c) Gᴴ g:=row_adjoint (stationaryWeight n c) hs G g hGc
      have ha2:rowBound (stationaryWeight n c) (1-H)ᴴ (1+a):=row_adjoint (stationaryWeight n c) hs (1-H) (1+a) hH'c
      have hh:=row_mul (stationaryWeight n c) hw ht Hᴴ (Gᴴ*(1-H)ᴴ) a (g*(1+a)) ha (by positivity) ha1
        (row_mul (stationaryWeight n c) hw ht Gᴴ (1-H)ᴴ g (1+a) hg (by positivity) hg1 ha2)
      rw [show a*(g*(1+a))=a*g*(1+a) by ring] at hh
      exact hh
    intro j
    have h:=hrow j
    have he:a*g*(1+a)=(1+a)*g*a:=by ring
    rw [he] at h
    simpa [Matrix.conjTranspose_apply,Complex.norm_conj,hs j] using h

/-- Exact stationary projection and its weighted native graph error,
using original H and actual evaluated G_0 row supplier. -/
theorem native_stationary_graph (n:ℕ) [NeZero n] (c:ℝ) (hc0:0≤c) (H G:Matrix (FullIndex n) (FullIndex n) ℂ)
    (hh:H*H=H) (hH:Hᴴ=H)
    (a g:ℝ) (ha:0≤a) (hg:0≤g) (hb:(1+a)*g*a<1)
    (hHr:rowBound (stationaryWeight n c) H a) (hHc:colBound (stationaryWeight n c) H a)
    (hH'r:rowBound (stationaryWeight n c) (1-H) (1+a)) (hH'c:colBound (stationaryWeight n c) (1-H) (1+a))
    (hGr:rowBound (stationaryWeight n c) G g) (hGc:colBound (stationaryWeight n c) G g):
    let C:=graphC H G
    let F:=graphF H C
    let b:=(1+a)*g*a
    let d:=2*b+b*b+(a+b)*(b*b/(1-b*b))*(a+b)
    Fᴴ=F ∧ F*F=F ∧ F*(H+C)=H+C ∧
    rowBound (stationaryWeight n c) (F-H) d ∧ colBound (stationaryWeight n c) (F-H) d:=by
  let C:=graphC H G
  have hc:=native_graphC_bounds n c hc0 H G a g ha hg hHr hHc hH'r hH'c hGr hGc
  exact graph_exact_weighted_closure (stationaryWeight n c)
    (fun i j=>torusWeight_ge n c hc0 i.1 j.1)
    (fun i=>torusWeight_diagonal n c i.1)
    (fun i j k=>torusWeight_triangle n c hc0 i.1 j.1 k.1)
    (fun i j=>torusWeight_symm n c i.1 j.1)
    H C hh hH (graphC_left H G hh) (graphC_right H G hh) a _ ha (by positivity) hb hHr hHc hc.1 hc.2

end
end XuGap.ActualNativeStationaryGraph
#print axioms XuGap.ActualNativeStationaryGraph.native_graphC_bounds
#print axioms XuGap.ActualNativeStationaryGraph.native_stationary_graph
