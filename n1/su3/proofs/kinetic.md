# Two finite readings and exact return to the input conditions

OpenAI Codex, 2027-01-01. We use [the short lift rules](../../research/overlap_adjoint_20261205/overlap_occupied_lifts_dec24.md),
[the wave fit](../../research/overlap_adjoint_20261205/overlap_occupied_wave_dec24.md),
[the four-seam prescription](../../research/overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md)
and [the gauge fit](../../research/overlap_adjoint_20261205/overlap_occupied_reset_dec24.md).
We give the application including the two SU(3) normalizations.
The starting bounds are [components (1)](components.md), with
the two short zeros of [inherited](inherited.md). Use $n_0$
so large that $q_g=2\pi/n_0\le e^{-L}$ and all required local
hulls fit. Put $q_f=\pi/n_0$ and $e=(1,1,1,1)$. At level $s$,
$n_s/n_0=3^i L^s$ is odd. Thus $\pm q_f e$ are on the actual
spin mesh and $q_g e_0$ on the gauge mesh throughout.

## 1. Symmetries and readings

Carry every internal spin path on its support, including paths
inside grouped powers, contractions and hybrid reads. A fine
nearest-neighbor step projects to a zero or unit parent step
and a period projects to a period. A short final box therefore
trivializes the spin line on every projected ancestor read.
All internal signs cancel, leaving only the endpoint signs of
the selected lift. Keep the same signed lifts in the numerical
completion and its negative in inherited §3. On this equal-side
all-AP family every signed permutation preserves the spin
structure with the requisite seam repositioning. Symmetrize
additive identities together with all their mask corrections.
In canonical comparison expansions use the centered generator
$d\Gamma(C)-\operatorname{Tr}C/2$ even for an individual term.
Its sum is unchanged for a true graph, and the reversal law in
changes §1 now holds also for extended matrices. The added
scalar differences retain their diagonal reads. Ends and
contractions transform by the same rules since, after the
common scalar is stripped, the particle-hole excitation basis
on the output wedge is independent and multiplication by a
displacement exponential is invertible. Use both ordered
contractions when exchanging types. Choose masks on site
tensors before summing coordinates. Average at fixed arity
in kernel expansions, without a common random axis shared
by separated components. This proves the required symmetries
on the new labels. Real parameters give quaternionic reality,
and the identities extend complex linearly.

At identity write $P_{E'}(p)$ for the two-leg particle-hole
sum between $1-P_M(p)$ and $P_M(p)$ at the outgoing width.
Use centered lifted second-slot displacements with the lift
sign removed, sharing ties equally with their respective signs.
Take $P_{<}$ from the short supports $n<m_L=\lceil L^{1/3}\rceil$.
By the modulo-six rule no other two-leg types occur.
At zero $P_M=P_-$ and the four
$T_\mu=(i/2)P_+\gamma_\mu P_-$ span the complex minus-to-plus
block, with $\operatorname{tr}_4 T_\mu^*T_\nu=\delta_{\mu\nu}/2$.
The constant adjoint intertwiner is scalar. Proper pair flips
exclude a constant vector and a nondiagonal derivative tensor.
Signed permutations equate the diagonal entries. Differentiating
the projection identities then gives
\[
 P_{<}(0)=0,\qquad \partial_\mu P_{<}(0)=J_{<} T_\mu\otimes1_8.
\]
The scalar $J_{<}$ is real for real data by the simultaneous
quaternionic sign changes of $T_\mu$ and the momentum derivative.
Define
\[
 W(E')=\tfrac14\operatorname{Tr}\!
 \left[(T_0^*\otimes1_8)
       \frac{P_{E'}(q_f e)-P_{E'}(-q_f e)}{2q_f}\right].             \tag{1}
\]
The prefactor is $1/(8/2)$. Averaging the first endpoint over
sites bounds the lifted zeroth, first and second moments by the
old slot weight since each displacement satisfies $|d|_1\le8 d_o$.
Use bands §1 for the two projector derivatives. Taylor on the
short list and cancellation of the constant in the difference
on the long list give, at cover exponent $A\ge1$,
\[
 h^2(|W|+|J_{<}|)\le C_w\|E'\|_A,\qquad
 h^2|W-J_{<}|\le C_w(q_f+e^{-A m_L})\|E'\|_A .                      \tag{2}
\]
There is no division loss at a fine mesh. Long lifts here use
the full torus with the four spin signs.

## 2. The trial wave

On an output ket the multiplier of degree $n$ in $\Phi$ is
$e^{zn/2}$. Relative to the filled plus wedge this equals the
exterior action of $e^{-z(P_+-1/2)}$ times $e^{z\dim G_+/2}$.
Taking the ratio of complementary to occupied blocks on the
free output gives the graph derivative
\[
 D(p)=-(1-P_M(p))P_+P_M(p),\quad D(0)=0,\quad
                               \partial_\mu D(0)=-T_\mu .
\]
Use its full cover Fourier coefficients with the four signs,
average coordinate paths in the adjoint, keep their good
indicators and average endpoint anchors. This array $\mathcal D$
has $\|\mathcal D\|_A\le C_A h^2$ and $|W(\mathcal D)+1|\le C q_f$.
Indeed the fixed strip pays any of the six path derivatives
and the cover $C(1+l/b)$ of a length $l$ after delay. On the
physical mesh the full symbol is recovered. Reversal changes
$P_M$ to its complement and $P_+$ to $P_-$, yielding precisely
the transformed negative adjoint.

At $z=0$, [cumulants (1)](cumulants.md) and inherited (2)
give $\|E'(0)\|_A\le C_A w(x)/L$. On a common zero-extended
label list we have
\[
 \|E'(z)-E'(0)-z\mathcal D\|_A\le pg|z|,\qquad |z|\le g.             \tag{3}
\]
Here is the subtraction in this estimate. Extract the total
$\log\lambda_z(1,1)$ in place of $\log\lambda_0(1,1)$ in
components (2), term by term on the flat trace. Subtract each
flat linear graph response along the same lifted displacement.
The free graph before the wave is zero on the cover, so these
subtractions sum to $D$. The transported stencil depends only
on raw output links. Move it through the integral before masking,
then attach the missing positive terms on failed path predicates,
at hit $C_{L,h}(1+b)^C |z|$. Exterior multiplication here
commutes. The remaining linear-in-wave exponent vanishes at
flat arguments, so on short protected rectangles its first
variation and six normalized derivatives cost $pg|z|$ by
components §3. Quadratic wave terms cost $p|z|^2$ by bands §3.
Long differences cost $C_{L,h}e^{-c_L b}|z|$. For short failures
differentiate the full bounded exponential on its seed product
along the segment, using its rate reserve. For changes to word
kernels vary their wave separately on a smaller fixed disk from
bands §3 on which the open sums increase at most twofold and
the contraction sums stay bounded at fixed $L$. Each such
nonconstant occurrence already has an incoming weight or a
seed. The connected majorant is $pg$ there. Cauchy for each
label followed by summation gives $pg|z|$. For a marked additive
insertion rescale to the tree threshold as in components §5 and
undo one multiplier. This proves (3), with all comparisons
using the same raw tree and fixed branches.

Set $r_z=32 C_w C_A w(x)/(Lh^2)$ with both constants at least
one. Choose the side and delay so $r_z<g/2$ and
$C q_f+C_wpg/h^2\le1/16$. Then
$|z+W(E'(z))|\le3r_z/32$ on $|z|\le r_z$.
Cauchy gives derivative at most $3/16$ on the half disk.
Iteration yields a unique fixed point there, real on real
data and holomorphic on the fixed parameter domain. Thus
\[
 W(E'(z))=0,\qquad h^2|z|+\|E'(z)\|_A\le C'_A w(x)/L .
\]
At this point add $J_{<}$ times the nearest-neighbor stencil
$-\sum_\mu T_\mu\sin p_\mu$ on a short support and its negative
on a containing support of cover exactly $m_L$. Covariantize
with the same signed adjoint links, transporting both copies
and anchors together. Grow the support by nearest neighbors
until the first equality, possible since one added point costs
at most one ball and the entire torus needs more. Average
the signed images. Choose $L\ge A m_L$ so (2) pays the whole
$C_A h^2 e^{A m_L}|J_{<}|$ cost. The projected derivative of
the stencil is $-T_\mu$ since its value is zero. The short
derivatives now vanish, the full reading is unchanged and
the negative of the net masked sum attaches on the larger
failed support. These moves have no scalar entry.

## 3. The scalar kinetic term

Let $\rho\le C_A w(x)/L$ be the current regular bound, retaining
enough exponents above one for the following operations. For
each short scalar $f_i$ at $X_i$ extract $c_i=f_i(1)$ by
$\chi_i f_i=c_i+\chi_i(f_i-c_i)-(1-\chi_i)c_i$. The last
term meets a flag. Its Hessian at identity factors through
the pair of constant curls on affine inputs since gauge
covariance kills gradients and curl-free affine links are
gradients of quadratic site polynomials on the lift. For
the latter assertion take a symmetric slope matrix and adjust
the linear coefficient by minus half its diagonal for the
forward differences. Extend the site function periodically
off the tested patch. Color invariance kills the first derivative.
Let $B_i$ denote the resulting bilinear form. The weighted
sum of $\|B_i\|$ at an anchor is at most $C\rho/(t')^2$ by
using affine potentials centered there.

Use the traceless clover at the anchor, averaging the four
signed plaquettes with sign product and the Lie coordinate
of stationary §1. Its first variation on affine fields is
the constant curl and its normalized derivatives on the good
stencil cost $Ct'$. Subtract $\tfrac12 B_i(\mathcal C,\mathcal C)$
on the common enlarged mask and retain the old-mask difference.
This sets each remaining short affine Hessian to zero.
At each root the removed clovers sum to
$d_{\rm loc}|\mathcal C|^2/2$, in the metric $-\operatorname{tr}/3$,
by the scalar adjoint commutant, reflections killing distinct
planes and axis permutations equating the diagonals. This
uses one site per gauge site. Align the removed masks on
the clover stencil with signed corrections. Then
$|d_{\rm loc}|\le C \rho/(t')^2$.

Decrease the retained coupling $\beta_*=\beta+u_{g,s}+u_{f,s}$
by $d_{\rm loc}$ and subtract $d_{\rm loc}\mathcal A'$ in
the positive exponent. Combine this with the removed clovers
by using the clover response at each direct or squared-row
atom on the cover as in (15.8)–(15.10) of
[curvature conversion §4](../../research/overlap_november_uv_suppliers_20270102/inherited_contraction_and_cumulants.md).
Their summed response is the unit clover
square by the zero-momentum metric, including winding atoms.
On common good supports retain the clover response minus
the atom, and the negatives of the two classical corrections.
These have the required short zeros. The regular cost is
\[
 C_A|d_{\rm loc}|(t')^2+C_{L,A}|d_{\rm loc}|(t')^3\le C'_A\rho
\]
by the metric moments before $L$ and (9.2) after delay. Restore
actual clipping on failed predicates. The compact direct-price
error costs $C |d_{\rm loc}|(t'+(t')^2)$ there. For the square
rows include the selector stencil so goodness implies selection.
The remaining discrepancy costs $C_L(1+b)^C |d_{\rm loc}|(t')^2$
in hit by the exponential reserve on both relaxed chords. In
the correction use minus the actual price plus the masked
price times $d_{\rm loc}$. These and the old-mask terms meet
flags and satisfy components §5.

## 4. Finite gauge wave and scalar total

Use $X=i\sqrt{3/2}\,\mathrm{diag}(1,-1,0)$ and
$A_q(u,\mu)=\delta_{\mu1}X\sin(q u_0)/q$, $q=q_g$. For the
remaining array $E_1$ let $G_q$ be the second derivative of
its full scalar sum on $\exp(v A_q)$ at zero divided by $n_s^4$.
All indicators equal one there. For a term at $o$ gauge away
the constant by the site potential
$X\sin(qo_0)r_o(u)_1/q$ with centered periodic coordinates
$r_o$. Off the coordinate reset the resulting direction costs
$C d(o,u)$ and on the reset at most $C n_s/q\le C n_s^2$
with distance $\ge n_s/2-1$. Short terms have no reset.
Subtract their affine direction
$\delta_{\mu1}X\cos(qo_0)r_o(u)_0$ in the Taylor comparison.
The error costs $C q(1+d(o,u))^2$ and the affine Hessian is
zero. Thus at an intermediate exponent $1<A_1<A$,
\[
 |G_q(E_1)|\le C(t')^{-2}
                (q+e^{-A_1 m_L})\|E_1\|_{A_1}.
\]
For $\kappa_q=G_q(\mathcal A')$ the unit wave curl has mean
square $2\sin^2(q/2)/q^2\ge2/\pi^2$. The uniform positive
metric gives $\kappa_q\ge c>0$. Set $d_q=-G_q(E_1)/\kappa_q$.
Increase the coupling by $d_q$ and add $d_q\mathcal A'$ to
the correction. Place each short atom on a containing support
of cover $m_L$ by the preceding rule. The cost
$C_{A_1}(t')^2 e^{A_1m_L}|d_q|\le C'_{A_1}\|E_1\|_{A_1}$
leaves the short zeros unchanged. Keep all mask and clip
differences with the reversed signs of §3. They obey the
attachment estimate even with fixed powers of $1+b$ since
$|d_q|+|d_{\rm loc}|\le C_{L,h}w(x)/(t')^2\le C_{L,h}/S_x$.

Combining §§2–4 gives one exact step with
\[
 \beta'=\beta+u_{g,s}+u_{f,s}-\Delta_s,\quad
 \Delta_s=d_{\rm loc}-d_q,\quad |\Delta_s|\le C_{L,h}/S_x ,
 \quad W(E')=G_q(E')=0 .
\]
The final regular and exceptional norms at exponent one are
each $\le w(x)/1000$ by first choosing $L$ for the finitely
many pre-$L$ constants in $C_A w(x)/L$, then $h$, the delay
and minimum side. The short conditions are restored. For
the total scalar take the logarithm of components (2) with
$\lambda_z$ in place of $\lambda_0$ plus $\sum c_i$. Thus
$|u_s-u_{s+1}|\le C_{L,h}(1+\log y)n_s^4$ by the eight-real-
dimensional noise estimate, fixed Gram gap and local determinant
bounds. Every operation is holomorphic in the trial band
interior with fixed predicates by the convergent series,
holomorphic iteration and common label choices. The new
threshold is precisely $\tau(x)$, and $w$ is decreasing after
delay by its logarithmic derivative. The array bounds therefore
fit the next step. Consecutive couplings still have to be solved
simultaneously.
