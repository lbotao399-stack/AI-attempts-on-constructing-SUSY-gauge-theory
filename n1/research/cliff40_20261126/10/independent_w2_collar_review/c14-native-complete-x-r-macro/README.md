# Simultaneously full native x and r, fixed m=0, true macro quiet exterior

Physical setup is the original N6 beta8 anti-periodic native field.
Bare mass m=0. x ranges over its entire genuine SU(2) radial and
angular law; r ranges over its full genuine SU(2) chord-.002 cap
(radial and angular). p keeps its original physical .002 radial
law with the two matched color1 axial orientations. Quiet Q is
U0(0,0,0,1), fully integrated except chord <=.001. True w stays
on the fixed color3 Cayley 2.5e-7 value; all unmentioned exterior
fields fixed. Not ambient support, arbitrary p angle, or nonzero mass.

Native r and x strong source/Pf coupling is always carried within
the same pointwise reverse Q→r matrix solve. For fixed native x/p/w
first eliminate their 24 factors. Construct exact affine-in-r
clover source by the original loop, then establish each genuine Q
node's factor and inverse on the r ports. Physical r rank8 solves
retain native B, C, phase, and positive Pf. Original 36-node full
Q rule and original 36-node .001 Q cap rule are both evaluated at
each new physical r row. The known exact quiet Wilson mass fraction
multiplies the cap numerator and cap denominator before subtraction.
Never subtract independently normalized ratios.

Both direction rule bridges are exact: the weighted 14-node
axis/cube rule integrates all directional degree<=5; the six-axis
rule agrees for degree<=2 and both rules kill odd directional
moments. For each link separately, their raw signed difference
divided by (1-u^2)^2 is affine in its scalar quaternion component
u (signed cofactor degree<=4 plus direct clover ≤1). For the
anchored D and capD it must be constant (Pf degree<=4), checked
by overlap of two separately directed intervals. This remains
a polynomial identity after integrating the other links with
their true independent geometric/Wilson radial weights. No
x–r statistical independence is imposed on Pf or source.
Independent radial-first correction checks both nested joins.

The color3 physical half-turn fixes w, flips the p orientation,
and maps the entire matched x/r/Q angular roster into itself.
Therefore the exact one-node p-even multiplier is used only as
a LINEAR prefactor before the final closed angular sum: an
individual non-color3 x anchor is NOT a true p-integrated
conditional result. Any partial result reported for a complete
axis or sphere orbit has actually closed that parity. D uses the
certified same-law physical p transport, never the numerator's
one-node rule.

Audited roster and resource:
  * Reuse all six old paired color3 x bases.
  * 12 new low x bases, 12 new middle, 4 new high; both 14-entry
    even/odd lane rosters disjoint and each labeled physical point
    is written once. Existing completed filenames are skipped.
  * On 20 of these bases existing ±color1 r rows are reused and
    exactly 28 other r rows computed. Eight new middle x cubes
    have no genuine old aligned r rows and compute all 34.
  * 832 fresh native r branches, total 59,904 directed coupled Q
    atoms (full + cap). p parity and both r/x radial rules exact.
  * At most two one-thread CPU workers. Explicit BLAS/OMP/vecLib/MKL
    environment one. No Git, GPU, mass extrapolation, or production.

Partial replay from the staged native directory:
  python3 -W error e07_kl_wide_x_macro_q8_reverse_global_join.py --partial
Complete join after preserving both native lane ledgers:
  python3 -W error e07_kl_wide_x_macro_q8_reverse_global_join.py
A partial status cannot claim the joint full physical x/r sign.

Complete final gate PASS: 28/28 new x bases and both lanes ended.
Audit of native completion ledgers: 2016 distinct per-Q events
(72 per x), no duplicate, then all 832 r-branch shapes checked.
The 59,904 fresh directed coupled atoms all enter the exact join.
The full x angular spherical means with complete original r Haar
on the three true x radial nodes are:
 +1.7319109235627126e-16,
 +7.3291273999952503e-17,
 +8.9287793114639591e-18.
Unlike the r-axial control, all three full-x radial nodes now
have positive signed angular mean. Actual whole common raw
N >3.3646536190218663e-17. Ext true D belongs to
(.9315634372047491,1.0420149508648440), and original excluded quiet
D fraction <1.005021630212543e-7 in this physical chart.
With standard H/W>4900, same-law repaired ratio >1.582204047986408e-13.

For exactly fixed Cayley w=2.5e-7, sin(theta)<5e-7. The original
same normalized harmonic bound sin(theta)*H>.0049186 then gives
H/W>9837.2, because W<=1. Its old absolute tail bound .000364
with exp(-4)<.019 and sqrt(3)<1.733 gives sin(theta)*H<.006,
so exact W>=1-8(1-cos(theta)) gives H/W<12001. Thus the refined
actual fixed-w original repaired ratio lies between
3.176419930786299e-13 and 4.334202247080148e-13.
These constants are not for a wider w tube.

Same common raw normalization as complete-x/r-axial receiver:
r full angular gain >2.6256878186406148e-17 and factor
>4.5531926068648306 on that signed raw. No use of a product of
previous marginals. Bare m=0 only; p angular still matched axial
and all other nonnamed exterior links remain fixed. No Git.
