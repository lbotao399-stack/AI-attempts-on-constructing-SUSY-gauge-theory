# B08.5: quadratic localization error for delocalized physical legs

Dec 10 22:12 UTC. Same original overlap and marked source. This
turns a finite-patch envelope into an upper bound for a spatially
extended physical leg; no law, gauge fixing, or score is changed.

Let A be the Hermitian anchor with a fixed norm cap ||A||<=r<1,
and uniform row and column bounds on moments of its exponential
off-diagonal kernel through order two. This is the anchor sign
kernel after physical normalization, not a claim that exact overlap
has finite propagation. Let q be any degree-d polynomial (d>=1)
nonnegative on [-1,1]. On the periodic spatial torus choose a
real translated smooth bump chi_z(x)=chi(x-z), supported in radius R,
with sum_z chi_z(x)^2=1, and
sum_mu sum_x |chi(x+e_mu)-chi(x)|²<=C/R².
All multipliers act on scalar coordinates, trivially on spin/color;
one can also localize in time if periodic multiplication is used
on AP sections, without removing the AP seam.

Then, uniformly in torus volume and for *any* genuine leg W,

    ||q(A)-sum_z chi_z q(A) chi_z|| <= C(r) d²||q||infty/R²,

and contracting the two sides with W,W* yields the same error
times W*W in Loewner order. In particular huge numbers of translated
patches do not multiply the norm error. To compute a patch use the
actual A approximation and 21:42 linear-degree error on each
localized leg; summing those errors also uses sum_z chi_z²=I.

Proof. A Fourier transform of the localization channel gives the
exact averaged unitary conjugation
    sum_z chi_z Q chi_z = sum_k w_k U_k Q U_k*,
where U_k is multiplication by e^{ikx} and w_k are the squared
Fourier coefficients of chi with Parseval normalization.
Thus w_k=w_-k, sum w_k=1, and sum w_k |k|²<=C/R² by the finite
difference hypothesis and |k_mu|<=C|e^{ik_mu}-1| on the principal
dual box. This statement is valid for matrix-valued kernels. It
uses no Fourier translation invariance of A.

For each frequency k, interpolate the kernels as
A_t(x,y)=exp(it k dot d(x,y)) A(x,y), t in [-1,1], using a shortest
signed torus displacement, antisymmetric even at distance ties.
For integer Fourier modes, A_{±1}=U_{±k} A U_{±k}* exactly.
The moment assumptions and Schur test give
||A_t'||<=C|k| and ||A_t''||<=C|k|². For small enough |k|,
A_t shares fixed norm cushion r'<1. For other k, bound the
endpoint central difference trivially by 4||q||infty<=
C d²||q||infty |k|².

On the small-frequency path lift to the unitary V_t=A_t+
i sqrt(I-A_t²). The Sylvester equation for the square root and
its second derivative yield ||V_t'||<=C(r')|k| and
||V_t''||<=C(r')|k|² (the second contains -2(S_t')²).
Factor q(cos theta)=|p(e^{i theta})|² as in the 21:42 note.
For the fixed circle radius rho=1+1/d, twice differentiating
the contour p(V_t) gives terms with two exterior resolvents and
either V_t'' or 2 V_t'(z-V_t)^{-1} V_t'. The two exterior
resolvents are bounded after angular integration by their L²
averages as in that note. The middle one contributes at most
(rho-1)^{-1}=d. Consequently
||p(V_t)'||<=C d||p||circle |k| and
||p(V_t)''||<=C d²||p||circle |k|².
Differentiating p(V_t)*p(V_t) therefore gives
||q(A_1)+q(A_-1)-2q(A)||<=C d²||q||infty |k|².
Now pair frequencies, sum against w_k, and apply Parseval.
This proof never inserts a sharp energy projector into a
finite-range claim.

With the 21:12 adverse-sign q, the error is O(d²/(vR²)) original
leg norm squared, with d=O(v^-1 log(1/eps)). This is useful when
a physical source is extended but the candidate negative hard
return has a local patch estimate. It does not make R small at
the deepest soft scales, prove any local estimate under the true
law, or replace the conditional diagonal form coercivity.
