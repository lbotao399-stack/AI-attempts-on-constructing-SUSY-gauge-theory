# The original finite β8 Wilson/Pfaffian sign problem is quantitatively small on |m|≤1/41472

Exact original regulator: N=6 in four dimensions, normalized SU(2) product
Haar, standard Wilson plaquette price S, β=8, native AP real Wilson–Majorana
operator and original charge-oriented vacuum Pfaffian P_m. No imposed
terminal value, likelihood tags or conditioned source. The mass cap
includes both ε=1/64 finite rank-two witnesses from the companion package.

## Negative weight upper (no sampling)

At every field, P_m is positive for m>0 by Re D_W(m)≥m and continuity to
large positive mass, and P_0≥0 by continuity. Thus at a negative bare
m inside the cap, P_m<0 implies a root between m and 0 (including 0).
The proof in ../b08_haar_root_probability/README.md says existence of any
such root implies a real adjoint unit section of energy ≤η=1/41472.
At this tighter cap, its scalar site norm is ≥1/40 from the same exact
Green diagonal. With sphere chord net δ=40/(15552*4), the checker encloses
the product-Haar measure of this necessary event by <10^-14767 using exact
integer simplex/union comparisons. The action factor e^-8S≤1. Each native
row has squared norm ≤(4+η)^2+4, so Hadamard and the Pfaffian square-root
relation give |P_m|<10^5059. Hence Z_−<10^-9708 uniformly.

## Positive weight lower on the SAME original law

Gauge fix any periodic rooted spanning tree by successive conditional Haar
changes of variables. Its V−1 links become I; conditional non-tree link
variables remain independent normalized SU(2) Haar, giving exactly 3889
non-tree links. The periodic gauge covariance preserves the AP seam,
Wilson action and charge Pf orientation. This integrates the entire tree
Haar without counting overlapping gauge copies.

Condition these 3889 independent links on fundamental quaternion chord
≤r=39/200 from I. Each cap has normalized Haar volume at least h=.21 r³,
obtained by integrating the q0 density (2/π)√(1−q0²) from 1−r²/2,
using √(4−r²)>1.98 and π<22/7. The conditional mean quaternion is scalar,
with scalar mean at least 1−3r²/10: relative to density u^0.5 of u=1−q0,
the factor √(2−u) is decreasing, so lowers the mean from 3r²/10.
Each distinct non-tree link enters exactly six fundamental plaquettes.
Cap symmetry and independence then give E[S|cap]≤6·3889·3r²/10, also with
backwards links. Jensen bounds E[e^-8S|cap] below by exp(−8 E S).
The exact checker verifies exp(2.3)<10, hence this factor is >10^-926.

Uniform positivity on this cap does NOT require the free operator perturbation
norm to be smaller than its smallest singular value. Each link adjoint
rotation angle is at most 2r/(1−r²/4), since the fundamental Haar chord gives
angle 2 asin(r/2). Six temporal links give holonomy angle less than π;
the temporal AP half-Laplacian minimum is at least t²/3 for
t=1/2−2r/(1−r²/4)>0 (using π>3). The spatial form is nonnegative,
so Re D_W(m)≥γ=t²/3−η>0; Pf orientation stays positive by increasing m.

For magnitudes, use all 1296 original free Fourier singular values at
m=0: sqrt[(Σ(1−cos p))²+Σ sin² p], temporal p=(2j+1)π/6, spatial 2jπ/6.
Each value has multiplicity 12; checker floors them with rational √3
and integer sqrt. Wilson projectors on each forward/backward pair are
orthogonal, giving ||D_m(U)−D_0(I)||≤8r+η. Singular value Weyl applied
in sorted order gives lower max(γ,σ_free−8r−η) for each true singular value
(using certified lower bounds for free values). The Pf magnitude is the
square root of the full determinant magnitude, hence exponent 6 on each
momentum. The verified exact rational product of these bounds and h^3889
is >10^-8298. With the Wilson Jensen bound the positive absolute weight
Z_+ is strictly >10^-9224.

Thus Z_signed=Z_+−Z_−>10^-9225 and
Z_signed/Z_abs=(1−Z_−/Z_+)/(1+Z_−/Z_+)>1−2·10^-484.
Negative open support is real and allowed; the inequality concerns its
weight in the original finite vacuum law. Independent review separately
verified the argument with looser constants at r=.19. This does not give
a Ward D/B sign, the fixed-output trajectory or any uniform continuum limit.
Run `python3 -I -B check.py`; all advertised exponents are compared by
exact integers/rationals, not numerical logarithms. No factors or GPU.
