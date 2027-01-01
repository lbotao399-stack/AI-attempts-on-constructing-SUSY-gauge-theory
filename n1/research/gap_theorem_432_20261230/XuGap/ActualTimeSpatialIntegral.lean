import XuGap.AxisMotion
import XuGap.RestSpace

noncomputable section

open MeasureTheory Set Topology

namespace XuGap

theorem actualJointVector_time_space (t:ℝ) (y:Spatial):
    jointVector (t,y)=t • axis 0+spaceVector y:=by
  ext j
  cases j using Fin.cases
  · change t=t*1+0
    ring
  · rename_i j
    change y j=t*0+y j
    ring

end XuGap
