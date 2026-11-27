# Quantitative negative sign support for the unusual finite N6 field

Exact m=-163/10240000 on the previously verified rational epsilon=1/64
field. The supplied-vector replay verifies f<-3e-7, ||F||<1/800 and complement
sigma_min>109/1000 at this node, where F is Schur divided by epsilon².
Kramers pairs make the unscaled four-dimensional Schur gap exceed 3/51200000.

Perturb *all* physical links independently within a normalized fundamental
chord radius R=10^-9. Adjoints differ by at most 2R and orthogonal Wilson
spin projectors per axis give ||delta D||≤8R. The actual Schur satisfies the
two-sided elimination identity
S_new−S_old=[I,−U_old C_old^-1](D_new−D_old)[I;−C_new^-1 V_new].
Both graphs are bounded using the certified complement and old off-diagonal
size ≤1/64, so the exact rational upper for the Schur perturbation is
994009/95047993024000 and its smallest singular value remains >4e-8.
The perturbed complement retains singular floor >1/10. The connected
product ball is therefore strictly Pf-negative, and
|Pf| ≥ (1/10)^7774(4e-8)^2 everywhere by Schur determinant times complement.

Use product-Haar only as reference: each link cap has normalized mass
at least (49/330)R³. The Wilson action increases by at most 4*7776*R
from the exact normalized 2-cell repeated action rebuilt from the field.
Combining yields strictly positive unnormalized original absolute
negative weight at beta8; its lower bound has diagnostic log10 about
−179660.75. The explicit analytic expression (not the diagnostic float)
is the bound. This is negative sign support, not dominance, a useful
probability mass or a Ward bracket. The tiny-deformation marked
cofactor is not assumed here.

Replay (stored solutions only, no factor):
`python -B -W error negative_ball_replay.py PATH_TO_PINNED_53_SOURCES`.
