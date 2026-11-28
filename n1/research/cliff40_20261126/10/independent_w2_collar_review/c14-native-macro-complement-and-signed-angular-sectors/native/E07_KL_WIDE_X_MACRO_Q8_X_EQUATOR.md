# Original x has a whole physical azimuth, still no polar-area claim

Original N6 AP beta8 m=0, w fixed actual color3 Cayley 2.5e-7,
p/r exact full axial radial laws and physical quiet Q out of chord .001.
At the original middle x radial node, hold x vector in color1/color2
plane and release the entire azimuth with exact circle Haar density.
The true x Wilson factor is independent of azimuth (six original faces,
other links identity); original weighted Pf/source still depend on it.
This opens a complete nontrivial continuous angular coordinate, but is
not positive 2-dimensional angular area (no change in polar latitude).

Original Pf/cofactor degree in x quaternion <=4, direct observed source
is affine in x, so the integrated native numerator at fixed x radius is
an azimuth trig polynomial of degree <=5. Quiet integration and matched
p/r integration are exact linear operations and preserve that property.
The complete circle is integrated by six equal root-of-unity anchors.
The color3 half-turn sends x(phi) to x(phi+pi), flips p/r axes, leaves
w invariant and preserves the quiet complement. Pairing x antipodes
before the old one-node p multiplier gives true p radial numerator;
there is no claim that an individual fixed x angle can use that
multiplier by itself. For the denominator pstar is used only as an
anchor for the proven same-law Pf multiplier across the actual p law.

For non-small azimuth sectors, the already p/r/quiet-integrated
numerator is pi-periodic by exactly this symmetry. Fourier frequencies
are therefore only 0,±2,±4, not a fitted smoothness assumption.
Recover these five signed coefficients with the three existing
antipodal pairs plus two new pairs (30° and 90°). Use no reflected-angle
assumption on sine terms: solve interval coefficient system and replay
a second closed-form inversion, then cover whole specified arcs by
interval trigonometric ranges. Same denominator from pstar even
Fourier polynomial and original rank8 p motion. Genuine positive
and negative angular results do not cancel pointwise or imply any
ambient/full x polar sign.

Replay Mac native/:
  for j in 0 1 2 3 4 5; do
    "$HOME/miniconda3/bin/python" -W error e07_kl_wide_x_macro_q8_pr_equator.py "$j"
  done
  "$HOME/miniconda3/bin/python" -W error e07_kl_wide_x_macro_q8_equator_join.py
  for j in 6 7 8 9; do
    "$HOME/miniconda3/bin/python" -W error e07_kl_wide_x_macro_q8_pr_angular_extra.py "$j"
  done
  "$HOME/miniconda3/bin/python" -W error e07_kl_wide_x_macro_q8_angle_sectors.py

Whole-azimuth joined actual result (2592 directed atoms, no pending
nodes): raw N>2.5603215096740952e-17, physical D∈
(.9259238311694,1.0357066807342), repaired ratio
>1.2113058292248076e-13. Do not average independently normalized
angle ratios. Actual N and D retain their shared original weights.

Non-small strict angular sectors are certified after the four additional
antipodal receiver solves (1728 additional directed atoms):
  * Every azimuth in [-33°,33°] modulo 180°: repaired N/D <
    -3.50915837062e-15, original conditional D fraction >.32780072879.
  * Every azimuth in [34°,146°] modulo 180°: repaired N/D >
    +6.33661116649e-15, original conditional D fraction >.55626790340.
No sign on the uncovered angular gaps. D in this statement is the
true p-integrated same-law D, uniformly enclosed by
(.9259238311650, 1.0357066807391) over the equator. The nonzero
Fourier coefficient bounds are centered at
[2.560321509674095e-17,-6.477152732457013e-17,
1.337114493645714e-23,3.774858272636987e-28,7.086550442336804e-35].
In particular, no odd sine term or high Fourier mode was discarded.
The two signs hold on macroscopically wide continuous angular arcs,
not on inferred small balls; still no claim of 2D angular area.
