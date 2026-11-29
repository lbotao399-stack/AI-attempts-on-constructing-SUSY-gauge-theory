# The temporal winding budget and the available absolute current anchor

29 November 2026 UTC. Human operator: Li Botao. Author and independent
acceptance reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/oriented_acceptance_35`. This is an internal AI calculation,
not human refereeing or formal proof certification.

Immutable scientific input: PR 218,
`c8b274878f901690f7f3a9e6861bcdaba3c1fdf3`, tree
`352b70b2cac5afa684992af3afd65d48dc84ab47`. The unchanged domain is

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
\beta_N=4\log N,\qquad |m|\le1/2592.
\tag{1}
\]

This calculation addresses the positive part `0<m<=1/2592` of that
same mass cap. It compares the proposed positive-mass temporal winding
estimate with an already accepted lower bound for the actual physical
current. It proves a lower bound on the **computed upper error budget**.
It gives no lower bound on the actual error and no impossibility theorem
for a sharper source-sensitive comparison.

## 1. Exact inherited current inputs

The available explicit absolute anchor used here is equation (3) of
`b08_current_comparison_20261128/temporal/complete_current_absolute_normalization.md`,
under `n1/research/cliff40_20261126/15/` at the immutable input. Its Git
blob is `ee87acb2932d1e72a5e80942dcbd982323f8d115`, 9,441 bytes, with
SHA-256 `8c4fefa999d9fb278b36db74696a27d2d540670129da7ce58627e81e7436bf10`.
It retains the complete physical trace and both thermal orientations:

\[
c_2(t;m,4\log N)
\ge
\frac{\exp[-(2240N-6800+6\log2)N^3]}
{N^3(4\log N)^{64(N-3)N^3}}>0.
\tag{2}
\]

Equations (9)--(11) of the inherited
`b08_blocked_mass_20261129/block/original_cut_block_response.md`
(Git blob `84a2fa8786255c05441d438922c1907d6d93d44d`, 12,820 bytes)
give the complete original current row norms

\[
\|\chi_t\text{ as a spatially summed row}\|\le12N^{3/2},
\qquad
\|\chi(0)\text{ as a row}\|\le12.
\tag{3}
\]

Both original spinor trace functionals are bounded by four times the
full output-matrix norm. The color vector, all four spinor outputs and
every clover leaf remain in (3). A clover's gauge support does not move
its gluino row: the two original current fermion supports are the
actual slices `0,t`. No source term is deleted.

## 2. Direct covariance and normalized Pfaffian contributions

The proposed temporal reduction resums the complete spatial Wilson
block before expanding the temporal hopping. For `m>0`, its norm ratio
is at most `1/(1+m)`. When the fermionic seam lies on the long arc away
from the two source supports, a term which distinguishes periodic and
antiperiodic temporal fermions requires at least `N-t` temporal hops.
The resulting difference of the **full covariance block between those
two slices** has norm at most

\[
\frac{2}{m(1+m)^{N-t}}.
\tag{4}
\]

Equation (4) is a bound for this specified block, not a bound for the
full covariance difference without the source separation. Multiplying
the original source rows and the trace factor gives the direct error
budget for either complete fixed-field current Wick coefficient:

\[
4\,(12N^{3/2})\,12\,
\frac{2}{m(1+m)^{N-t}}
=\frac{1152N^{3/2}}{m(1+m)^{2N/3}}.
\tag{5}
\]

The full fixed-field current coefficient itself has absolute bound

\[
4\,(12N^{3/2})\,12\,\frac1m
=\frac{576N^{3/2}}m.
\tag{6}
\]

The same temporal reduction bounds the logarithm of the ratio of the
two oriented positive-mass Pfaffians by

\[
\frac{12N^3}{m(1+m)^{N-1}}.
\tag{7}
\]

The Wilson gauge weight is common. After integrating that weight and
normalizing both measures, their density ratio is bounded between the
exponentials of plus and minus twice (7). Consequently the complete
integrated comparison, including its partition-normalization term, is

\[
\begin{aligned}
&\left|\left.c_i(t)\right|_{\rm antiperiodic}
      -\left.c_i(t)\right|_{\rm periodic}\right|\\
&\quad\le
\frac{1152N^{3/2}}{m(1+m)^{2N/3}}
+\frac{576N^{3/2}}m
\left[\exp\!\left(\frac{24N^3}{m(1+m)^{N-1}}\right)-1\right],
\qquad i=1,2.
\end{aligned}
\tag{8}
\]

The physical denominator in (2) remains the original antiperiodic
`c_2`. Equation (8) compares two complete integrations; it does not
identify histories within the original numerator or determinant.
Neither normalized fixed-field source coefficient is assumed positive.
The normalization contribution in the second line of (8) cannot be
replaced by a relative error times `c_2` solely because the Pfaffian
density ratio is controlled. Such a replacement needs a separate bound
for the absolute source integral relative to the signed current.

For one centered source at the original `+1,-1` slices, the hop onset
is `N-t-1`. For one coarse source at `+3,-3`, it is `N-t-3`; for two
such linear coarse sources, it is `N-t-6`. These are the fermion-source
offsets. Their clover gauge support does not produce an additional
fermion hop loss. The complete cubic sources require the additional
fermion supports displayed in the temporal reduction itself.

## 3. Exact comparison of the exponents

The first nonnegative summand in (8), divided by the right side of
(2), is the direct-covariance part of the computed upper budget for
relative error:

\[
\begin{aligned}
\frac{1152N^{9/2}}m\exp\Big[
&(2240N-6800+6\log2)N^3\\
&+64(N-3)N^3\log(4\log N)
-\frac{2N}{3}\log(1+m)\Big].
\end{aligned}
\tag{9}
\]

This is a quotient of an upper estimate for one error contribution and
a lower signal estimate. It is not by itself an upper bound on the
complete error, and it is not the actual relative error. The full
computed budget also contains the second nonnegative summand from (8).
For every parameter in
(1) with `0<m<=1/2592`, all inequalities below are exact:

\[
2240-\frac{6800}{N}\ge
2240-\frac{6800}{36}=\frac{18460}{9},
\qquad
\log(1+m)\le m\le\frac1{2592},
\qquad
\log(4\log N)>0.
\tag{10}
\]

Therefore the exponent in (9) is bounded below by

\[
\begin{aligned}
\frac{18460}{9}N^4-\frac{N}{3888}
&=2051N^4+\frac{N(432N^3-1)}{3888}\\
&>2051N^4.
\end{aligned}
\tag{11}
\]

The prefactor satisfies `1152/m>=1152*2592=2985984`. Hence the computed
budget component in (9) obeys

\[
\boxed{
\text{the computed budget component in (9)}
>2985984\,N^{9/2}\exp(2051N^4).
}
\tag{12}
\]

This holds uniformly throughout the positive original mass cap. The
offsets in the centered and coarse sources weaken the temporal decay
further. Adding the second nonnegative summand in (8) also cannot make
the full displayed budget small. Products normalized by `c_2(t)^2`, as in
the original mixed Ward numerator, incur the corresponding twice-used
signal exponent unless a new correlated estimate avoids these absolute
bounds.

Equations (9)--(12) show exactly why **these two estimates, combined in
this way**, do not certify a small error relative to the complete
separated-current signal. They do not show that the actual error
grows, that no sharper current lower bound exists, or that a direct
signed calculation is impossible. In particular they do not orient the
surviving electric/magnetic center, evaluate a physical endpoint,
exclude the determinant at a candidate mass, or construct the required
small-residual family.

## Verification and scope

`verify_current_relative_comparison.py` checks the source-norm constants,
the exact exponent subtraction and the all-admissible-period lower
bound by symbolic rational identities and inequalities. Its source
inputs are the two frozen blobs identified above. The all-volume
covariance and Pfaffian estimates (4), (7) require their separate
temporal-reduction proof; the arithmetic verifier is not a numerical
evaluation of a Wilson gauge integral.

This note claims zero new completion credit. The ledger, acceptance
criteria, protected PR 217 lane and all inherited files are unchanged.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/oriented_acceptance_35`.
