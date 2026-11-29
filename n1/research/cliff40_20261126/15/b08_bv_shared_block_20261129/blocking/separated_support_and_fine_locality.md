# Original separated sources under the exact one-slice BV block

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
internal agent `bv_block_36`. Date: 29 November 2026.
Task `cliff40-15`, original Wilson–Majorana B08.3.
Input PR #222, commit `e0af6b5b5d20183686d12ec51de5a99071bc8364`,
tree `d0f4f5656202495ba9080183d5d6707f016ca63e`.

This note specializes the inherited exact block to the **actual**
original separated sources and proves explicit all-link spatial
locality and remainder estimates. It retains the original mass,
`3|N`, `N>=36`, `t=N/3`, antiperiodic time, and
`beta_N=4 log N`. It supplies no signed integrated center or tuned
mass. The input block and original source laws are copied, with
immutable identities, under `inputs/`.

## 1. The exact source specialization

The fine variables are exactly those of the inherited block: the
whole Majorana slice at time one, all spatial links on that slice,
and the second temporal link in each product
`V=U_(0,0) U_(1,0)`, `W=U_(1,0)`. The original first link is
`V W^(-1)`. All other fields are retained. The seam from `N-1` to
zero, the original two thermal arcs and their marks are unchanged.

Use the inherited retained/fine subscripts `r,f`, original skew
matrix `A=CD_W`, and the original full source rows `F_s`:

\[
 A_{\rm retained}=A_{rr}-A_{rf}A_{ff}^{-1}A_{fr},\qquad
 K_{12}=F_{1f}A_{ff}^{-1}F_{2f}^T,\qquad
 R_s=F_{sr}-F_{sf}A_{ff}^{-1}A_{fr}.                       \tag{1}
\]

Every fermion in the original probe `chi(0)` is on time zero.
Every fermion in the original sink `chi(t)` is on time `t`.
The two centered differences use `S_0(t-1),S_0(t+1)` and
`T_0(t-1),T_0(t+1)`, whose fermions are on those displayed slices.
For every original admissible period these slices are disjoint
from slice one. The clovers multiply those fermions; they do not
change their fermion positions. Consequently, for every original
linear source row used by the six scalar readouts,

\[
 \boxed{F_{sf}=0,\qquad K_{12}=0,\qquad R_s=F_{sr}.}       \tag{2}
\]

This holds as a field identity, before any gauge integration and
for all masses in the original cap. Thus

\[
 \partial_mK_{12}=0,\qquad \partial_mR_s=0,
 \qquad XK_{12}=0,\qquad XR_s=XF_{sr}                    \tag{3}
\]

for any original even gauge derivative. The source rows in (3)
are explicitly bare-mass independent. The equality `F_sf=0` also
holds for their gauge derivatives. The last term `XF_sr` in (3)
is not zero in general: all original clover derivatives survive.
No source row is frozen artificially.

The exact fine Berezin integral of the ordered current/probe pair
therefore has the specialization

\[
 \begin{aligned}
 &\int d_C\lambda_f\,e^{-\lambda^TA\lambda/2}
                    (F_1\lambda)(F_2\lambda)\\
 &\quad=\frac{\operatorname{Pf}A_{ff}}{\operatorname{Pf}C_f}
 e^{-\lambda_r^TA_{rr}\lambda_r/2}
 e^{\lambda_r^TA_{rf}A_{ff}^{-1}A_{fr}\lambda_r/2}
                  (F_{1r}\lambda_r)(F_{2r}\lambda_r).
 \end{aligned}                                           \tag{4}
\]

No approximation or fermion restriction occurs in (4). The zero
conditional contraction in (2) is a support identity for these
sources; it does not set their complete two-source amplitude to
zero. All retained Berezin integrations and their signed complete
Pfaffian minors remain.

## 2. One common blocked odd probe, with all gauge contacts

The matrix `A_rr` is independent of every fine gauge variable:
every hopping term containing a time-one spatial link or either
of its incident temporal links has at least one fine fermion
endpoint. The remote sink rows and their clovers are also fine
gauge independent. Their gauge support lies between `t-2` and
`t+2`, disjoint from the fine block for `t>=12`.

The original probe's positive-time clovers contain fine spatial
links and the first temporal link `V W^(-1)`. Its negative-time
clovers also retain the original seam and slice `N-1` links. Keep
that entire gauge dependence inside the fine integral.

Split the original gauge action into the plaquettes containing a
fine variable and all remaining plaquettes, without changing any
plaquette. Denote these two sums by `S_(W,f)` and `S_(W,r)` only in
the following formula. The common four-output odd probe is exactly

\[
 \int dH(U_f)\,
 e^{-S_{W,f}/g_N^2}
 \frac{\operatorname{Pf}A_{ff}}{\operatorname{Pf}C_f}
 e^{\lambda_r^TA_{rf}A_{ff}^{-1}A_{fr}\lambda_r/2}
                        \chi(0)^T.                       \tag{5}
\]

Each of the six original unnormalized readouts is obtained by
pairing its unchanged remote sink, in its original order, with
(5), integrating the retained variables with
`exp[-S_(W,r)/g_N^2-lambda_r^T A_rr lambda_r/2]`, and applying
the original `tr(C G)` or `tr(C gamma_0 G)`. Thus **one** common
odd probe, not six unrelated source blocks, is sufficient.
The fine Haar integral in (5) contains all correlations between
the probe clover, fine Pfaffian and Schur exponential.

The Schur correction has rank at most the full fine dimension
`12 N^3`. Its Grassmann exponential therefore terminates after
`6 N^3` quadratic factors. The common vacuum interface polynomial
has boundary Grassmann degree at most `12 N^3`; the complete
odd probe (5) has degree at most `12 N^3+1`. Gauge integration
preserves these degree bounds and every signed coefficient.
It does not convert the result into a quadratic retained action.

## 3. Exact closure under the selected local Ward variation

The original commuting antiperiodic spinor `xi` is supported on
the current slice `t`. The original variation changes only the
Majorana field on that slice and links incident on it. Therefore

\[
 Q_\xi A_{ff}=Q_\xi A_{rf}=Q_\xi A_{fr}=0,
 \qquad Q_\xi\lambda(0)=Q_\xi\lambda(2)=0.                \tag{6}
\]

It follows directly that

\[
 \begin{aligned}
 Q_\xi\operatorname{Pf}A_{ff}&=0,\\
 Q_\xi[\lambda_r^TA_{rf}A_{ff}^{-1}A_{fr}\lambda_r]&=0,\\
 Q_\xi S_{W,f}&=0,\qquad Q_\xi\chi(0)=0.
 \end{aligned}                                           \tag{7}
\]

All equalities in (7) follow from disjoint support, not from a
conditional expectation or a canceled determinant. The whole
common vacuum interface polynomial and the whole odd probe (5)
are annihilated by this selected `Q_xi`.

The inherited antifield Hamiltonian `H_xi` has no fine component
for this local parameter. Its retained coefficients are fine
independent and unchanged by the temporal cotangent lift. It can
be pulled through the entire fine pushforward, coefficient by
coefficient. The local first-ghost BV defect is therefore the
same original full local Ward variation paired with (5), including
its point-split cubic polynomial. The block introduces no new
local first-ghost contact and does not remove the original defect.

For a general source variation or a general gauge derivative the
contacts in (3) and the original full BV source identity remain.
The selected support statement cannot be used to discard them in
a different coefficient. Both routes use the same exact block.

## 4. The mass score remains complete

Although the source corrections in (2) vanish, the fine density
has a nonzero mass response. In terms of the original Wilson
blocks, `A_ff=C_f D_ff`, `A_rf=C_r D_rf`, `A_fr=C_f D_fr`.
The temporal cross blocks are mass independent. Hence

\[
 \begin{aligned}
 \partial_m\log\frac{\operatorname{Pf}A_{ff}}
                         {\operatorname{Pf}C_f}
    &=\frac12\operatorname{Tr}D_{ff}^{-1},\\
 \partial_m A_{\rm retained}
    &=C_r[1+D_{rf}D_{ff}^{-2}D_{fr}].
 \end{aligned}                                           \tag{8}
\]

The conditional fine mass insertion itself is

\[
 \boxed{
 \left\langle\tfrac12\lambda_f^TC_f\lambda_f
                           \right\rangle_{\lambda_r}
 =-\frac12\operatorname{Tr}D_{ff}^{-1}
 +\frac12\lambda_r^TC_rD_{rf}D_{ff}^{-2}D_{fr}\lambda_r.
 }                                                        \tag{9}
\]

To check the sign, the conditional fine mean is
`-D_ff^(-1) D_fr lambda_r`. Skewness of `CD_W` implies
`D_fr^T C_f=C_r D_rf` and `D_ff^T C_f=C_f D_ff`.
Its ordered square therefore gives the second term of (9),
while the internal fine contraction gives the negative trace.

Differentiating (4) retains both lines of (8), the complete
retained mass insertion, and every gauge dependence in (5).
After the complete physical normalization it is still exactly

\[
 \partial_m\langle O\rangle
 =-\langle O\Sigma\rangle
 +\langle O\rangle\langle\Sigma\rangle,\qquad
 \Sigma=\tfrac12\sum_x\lambda_x^TC\lambda_x.              \tag{10}
\]

The full coupling response similarly retains the original gauge
action insertion and the partition contact. For a coefficient
containing `B_0`, its explicit cubic coefficient `1/beta` is also
differentiated. None of these contacts is removed by (2).

## 5. Uniform directional and cross-block bounds

For the quantitative estimates only, write `H` for the sum of
the three original spatial hopping terms on the fine slice:

\[
 H=\frac12\sum_{i=1}^3[(1-\gamma_i)T_i+(1+\gamma_i)T_i^\dagger],
 \qquad D_{ff}=(4+m)1-H.                                 \tag{11}
\]

Each summand in (11) is unitary on the complete spatial, color
and spinor space. This follows by multiplying it by its adjoint,
using `gamma_i^2=1`, commutation with the color/spatial shifts,
and `(1-gamma_i)(1+gamma_i)=0`. No field or spinor subspace is
removed. Consequently

\[
 \|H\|\le3,\qquad
 \frac3{4+m}\le\frac{7776}{10367}<1.                      \tag{12}
\]

The two temporal cross-block terms have the original complementary
spin factors. For a complete fine spinor `lambda_f`, their output
norm satisfies

\[
 \|D_{rf}\lambda_f\|^2
 =\left\|\frac{1-\gamma_0}{2}\lambda_f\right\|^2
 +\left\|\frac{1+\gamma_0}{2}\lambda_f\right\|^2
 =\|\lambda_f\|^2.                                     \tag{13}
\]

The different adjoint temporal links drop out of this norm by
unitarity and commutation with `gamma_0`. The adjoint calculation
for `D_fr` gives

\[
 \boxed{\|D_{rf}\|=\|D_{fr}\|=1.}                        \tag{14}
\]

These estimates are valid for every compact gauge field and every
original admissible period and mass. They do not bound the full
retained inverse or the physical response determinant.

## 6. Spatial decay and a common Schur remainder

For an integer `L>=1`, retain the first `L` terms of the exact
Neumann series. The complete inverse and its operator remainder
are

\[
 D_{ff}^{-1}=\frac1{4+m}\sum_{j=0}^{\infty}
                 \left(\frac H{4+m}\right)^j,
\]
\[
 \boxed{
 \left\|D_{ff}^{-1}-\frac1{4+m}\sum_{j=0}^{L-1}
                 \left(\frac H{4+m}\right)^j\right\|
 \le\frac1{1+m}\left(\frac3{4+m}\right)^L
 \le\frac{2592}{2591}\left(\frac{7776}{10367}\right)^L .
 }                                                        \tag{15}
\]

Every factor `H` moves at most one spatial lattice edge. If
`dist_N(x,y)` denotes the shortest periodic spatial graph distance,
all terms of degree less than that distance have zero kernel from
`y` to `x`. The full spinor/color kernel therefore obeys

\[
 \|D_{ff}^{-1}(x,y)\|
 \le\frac1{1+m}\left(\frac3{4+m}\right)^{\operatorname{dist}_N(x,y)}.
                                                               \tag{16}
\]

By (14), replacing the fine inverse in the entire retained Schur
matrix by the finite sum in (15) incurs **the same bound (15)**,
with no factor `N^3` and no factor four. Its correction remains
confined to the two boundary fermion slices. Every such truncated
correction is still annihilated by the selected local `Q_xi`.

For clarity, set `q=3/(4+m)` only in the following explicit
derivative-tail formulas. Differentiating the retained polynomial
itself, rather than replacing its derivative by its square, gives

\[
 \left\|\partial_m\left[
 D_{ff}^{-1}-\frac1{4+m}\sum_{j=0}^{L-1}
                   \left(\frac H{4+m}\right)^j\right]\right\|
 \le\frac{q^L}{(4+m)^2}
       \left[\frac{L+1}{1-q}+\frac q{(1-q)^2}\right].       \tag{17}
\]

For an original fine spatial-link derivative `X`, its full hopping
derivative has operator norm at most one and trace norm eight.
Indeed the two hopping directions have distinct endpoints, two
original spin positions each, and the adjoint generator has rank
two with its nonzero singular values equal to one. No rank-based
field deletion is made. The noncommuting product rule then gives

\[
 \left\|X\left[
 D_{ff}^{-1}-\frac1{4+m}\sum_{j=0}^{L-1}
                 \left(\frac H{4+m}\right)^j\right]\right\|
 \le\frac{q^{L-1}}{(4+m)^2}
       \left[\frac L{1-q}+\frac q{(1-q)^2}\right].         \tag{18}
\]

Fine spatial derivatives do not act on the temporal cross blocks,
so (18) also bounds the corresponding Schur derivative remainder.
General derivatives that act on a cross block retain both product
derivatives in addition to (18). The original clover source
derivatives in (3) are separate and are kept exactly.

## 7. The complete fine Pfaffian and its first gauge coefficient

The fine normalized Pfaffian has the exact real logarithm

\[
 \boxed{
 \log\frac{\operatorname{Pf}(C_fD_{ff})}{\operatorname{Pf}C_f}
 =6N^3\log(4+m)
 -\frac12\sum_{j=1}^{\infty}
       \frac{\operatorname{Tr}H^j}{j(4+m)^j}.}
                                                               \tag{19}
\]

The convergent operator logarithm is justified by (12). The
original gamma-five conjugation sends `H` to `H^dagger`, so each
displayed trace is real. Along `H` scaled from zero to its full
value, `Re[(4+m)1-H]` remains positive and the normalized Pfaffian
cannot vanish. It starts at `(4+m)^(6N^3)>0`, so (19) uses its
positive real branch throughout the complete fine gauge domain.
No positivity of the retained physical Pfaffian is inferred.

At the original spatial periods, no path of length one or three
closes. Each closed path of length two immediately reverses a
hopping direction, and its spin matrix vanishes. Thus

\[
 \operatorname{Tr}H=\operatorname{Tr}H^2
                  =\operatorname{Tr}H^3=0.               \tag{20}
\]

At length four, every surviving closed path is an elementary
spatial plaquette. For distinct spatial directions the complete
four-spinor trace of its ordered hopping factors is

\[
 \operatorname{tr}_{\rm spin}
 \frac{(1-\gamma_i)(1-\gamma_j)(1+\gamma_i)(1+\gamma_j)}{16}
 =-\frac12.                                              \tag{21}
\]

Each positive spatial plaquette has four choices of root and two
orientations. The adjoint trace is real and unchanged by inverse.
Consequently, with the sum over the original positive spatial
plaquettes on the fine slice,

\[
 \operatorname{Tr}H^4=-4\sum_p\operatorname{tr}_{\rm adj}U_p,
\]
\[
 \log\frac{\operatorname{Pf}(C_fD_{ff})}
              {(4+m)^{6N^3}\operatorname{Pf}C_f}
 =\frac1{2(4+m)^4}\sum_p\operatorname{tr}_{\rm adj}U_p
 -\frac12\sum_{j=5}^{\infty}
       \frac{\operatorname{Tr}H^j}{j(4+m)^j}.             \tag{22}
\]

This is an exact first gauge-dependent coefficient of the fine
weight, with the entire signed tail retained. It is not a signed
center for the physical Ward numerator. Odd winding paths at
longer odd spatial periods are not deleted from the tail.

Retaining the logarithmic terms with `j<L` gives the error bounds

\[
 \begin{aligned}
 \left|\frac12\sum_{j=L}^{\infty}
          \frac{\operatorname{Tr}H^j}{j(4+m)^j}\right|
     &\le\frac{6N^3q^L}{L(1-q)},\\
 \left|\partial_m\left[\frac12\sum_{j=L}^{\infty}
          \frac{\operatorname{Tr}H^j}{j(4+m)^j}\right]\right|
     &\le\frac{6N^3q^L}{1+m},\\
 \left|X\left[\frac12\sum_{j=L}^{\infty}
          \frac{\operatorname{Tr}H^j}{j(4+m)^j}\right]\right|
     &\le\frac{4q^{L-1}}{1+m}.
 \end{aligned}                                           \tag{23}
\]

The last line is for one original fine spatial link. It uses the
trace-norm eight just proved and cyclicity of the complete trace.
It is independent of volume. The mass and gauge-score errors in
(23) are part of the same differentiated density, not discarded
contacts.

## 8. Exact cancellation and an explicit trajectory truncation

The scalar `(4+m)^(6N^3)` in (19) multiplies every one of the six
unnormalized readouts, the vacuum, and the common blocked probe.
It therefore cancels exactly from both

\[
 \frac{P}{(Z_Nc_2)^2},\qquad
 \frac{\widehat\delta}{(Z_Nc_2)^2}.                        \tag{24}
\]

Its derivative `6N^3/(4+m)` remains in each raw mass score and
cancels only in these complete common ratios, or in the complete
normalized expectation. The field-dependent logarithm in (22)
remains in both independent histories. It is not replaced by its
average or canceled against a separate history.

For an integer accuracy parameter `p>=1`, choose

\[
 L_N=\left\lceil
       \frac{(p+4)\log N}{\log(10367/7776)}\right\rceil.
                                                               \tag{25}
\]

Then `(7776/10367)^(L_N)<=N^(-p-4)`. Equations (15) and (23)
give, uniformly on the actual trajectory and mass cap,

\[
 \begin{aligned}
 \text{inverse and Schur operator error}
     &\le\frac{2592}{2591}N^{-p-4},\\
 \text{fine logarithmic Pfaffian error}
     &\le\frac{62202}{2591L_N}N^{-p-1}<N^{-p},\\
 \text{fine mass-score error}
     &\le\frac{15552}{2591}N^{-p-1}<N^{-p}.
 \end{aligned}                                           \tag{26}
\]

The strict inequalities use `N>=36`, `L_N>=1`, and the exact
integer inequalities `62202<36*2591` and `15552<36*2591`.
These are trajectory-valid **fine-block approximation** bounds.
The corresponding relative scalar fine-weight error is bounded
by the exponential of its logarithmic error minus one.

The original shared normalized pairs in (24) still require the
complete retained Berezin/Haar functional. A small fine-operator
error or a small positive fine-weight error does not by itself
bound a signed source integral relative to `Z_N c_2`. The retained
Pfaffian/source density cannot be treated as a positive probability
measure. The packet's separate common-current estimate may combine
these primitive bounds with the inherited absolute lower bound on
`Z_N c_2` and a complete retained polynomial norm, at a much larger
explicit `L_N`. Such a result controls approximation error; it
does not evaluate the signed center or prove determinant exclusion
at a small-residual mass.

The exact block, its finite polynomial evaluation and its remainder
are identical for the direct Ward and first-ghost BV coefficient.
Both histories are retained for (24), and four for a squared
residual. No admissible tuned family has been constructed here;
the reviewed score and rubric remain unchanged.

## 9. Exact checks and their scope

`verify_separated_block_locality.py` executes five scientific method
groups and one input-provenance group. It checks all original clover
temporal supports at periods 36, 39 and 72; the complete 432-coordinate
spinor/color operator on each original period-36 directional cycle;
both full temporal cross-block norm identities; and the operator and
trace norms of all nine direction/color spatial-link derivatives.
The directional-cycle check tests the original spatial shift along
one direction, not a smaller physical spacetime integral.

The closed-path check enumerates all spatial words of lengths one
through four with complete four-spinor matrices. It finds six closed
length-two paths, all with zero spin factor, and ninety closed
length-four paths, exactly twenty-four with nonzero spin trace
`-1/2`. The eight rooted/oriented circuits per positive plaquette
give the coefficient `-4` in (22).

The geometric-tail and contact constants are checked by exact
rational algebra. The logarithmic cutoffs in (25) are computed
without floating-point logarithms by testing the equivalent rational
power inequalities. For example, the exact cutoffs at `N=36` are
`L=63` for `p=1` and `L=75` for `p=2`.

A separate eight-Grassmann-position algebra example checks (2),
(8) and (9) while the retained skew matrix has rank zero. Its full
vacuum Pfaffian vanishes, its four-retained-source coefficient is
`239/15`, and the two-source mass derivative is `-57487/3585`.
This is a finite algebra test, not a physical Wilson field, a source
restriction, or endpoint evidence. It shows explicitly that vanishing
fine source rows do not remove mass-score and boundary contacts.

The checker is read-only by default and prints its deterministic
receipt after comparing it with the frozen certificate. None of the
five groups evaluates the original gauge integral or a signed center.
