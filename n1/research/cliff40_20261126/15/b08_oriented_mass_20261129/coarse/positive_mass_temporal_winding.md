# Complete positive-mass temporal winding comparison

29 November 2026 UTC. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/coarse_mass_35`. Immutable scientific input:
PR 218, `c8b274878f901690f7f3a9e6861bcdaba3c1fdf3`.

**Proved here:** a complete spatial resummation gives an exact
gauge-uniform temporal decay bound and a comparison of the original
antiperiodic theory with the periodic fermion spin structure at every
positive mass. The comparison retains the oriented Pfaffian, every
original source polynomial, the connected mass and coupling responses,
and the independent gauge histories in products of amplitudes.

**Scope:** this computes no electric/magnetic signed center. Its errors
are absolute. It does not prove a determinant exclusion at a small Ward
residual, a tuned family, or a B08.3 increment. The comparison theory is
used only to estimate a boundary contribution; the physical regulator
and its separated current are unchanged.

## 1. Full spatial resummation

Use the complete Wilson matrix and original canonical Majorana field
from `inputs/current_and_ward.md`. Only in this section, `T_mu` denotes
the original adjoint covariant shift in that matrix. It is not the
electric current also denoted `T_0` in the source formulas. The shift
is unitary on all sites, colors and spinor positions and contains the
specified temporal seam sign. The matrix is exactly

\[
D_W(m)=m+4-\frac12\sum_{\mu=0}^3
\bigl[(1-\gamma_\mu)T_\mu+(1+\gamma_\mu)T_\mu^\dagger\bigr].
\tag{1}
\]

The full time-diagonal spatial block obeys

\[
\begin{aligned}
&\operatorname{Re}\left[
m+4-\frac12\sum_{i=1}^3
\bigl[(1-\gamma_i)T_i+(1+\gamma_i)T_i^\dagger\bigr]
\right]\\
&\qquad=(1+m)I+
\frac12\sum_{i=1}^3(T_i-I)^\dagger(T_i-I)\ge(1+m)I.
\end{aligned}
\tag{2}
\]

For `m>0`, its inverse therefore has operator norm at most
`1/(1+m)`. This uses every spatial hop; it is not a spatial hopping
truncation. The full temporal hopping satisfies

\[
\left[
\frac{1-\gamma_0}{2}T_0+
\frac{1+\gamma_0}{2}T_0^\dagger
\right]^\dagger
\left[
\frac{1-\gamma_0}{2}T_0+
\frac{1+\gamma_0}{2}T_0^\dagger
\right]=I.
\tag{3}
\]

Indeed `(1-gamma_0)(1+gamma_0)=0`, `gamma_0^2=I`, and the
covariant shifts commute with the constant spin matrices. Equation
(3) is an identity for the complete hopping operator. No physical
subspace, spinor output or state is removed.

Consequently the following series converges absolutely in the full
operator norm:

\[
\begin{aligned}
D_W(m)^{-1}
={}&\sum_{k=0}^{\infty}
\left\{
\left[m+4-\frac12\sum_{i=1}^3
 ((1-\gamma_i)T_i+(1+\gamma_i)T_i^\dagger)\right]^{-1}
\left[\frac{1-\gamma_0}{2}T_0+
      \frac{1+\gamma_0}{2}T_0^\dagger\right]
\right\}^{k}\\
&\hspace{18pt}\cdot
\left[m+4-\frac12\sum_{i=1}^3
 ((1-\gamma_i)T_i+(1+\gamma_i)T_i^\dagger)\right]^{-1}.
\end{aligned}
\tag{4}
\]

The norm of its `k`th term is at most `(1+m)^(-k-1)`.
Between time slices `u` and `v`, a term vanishes unless its `k`
temporal hops can connect those slices. Thus, for `0<=t<=N`,

\[
\boxed{
\left\|(D_W(m)^{-1})_{t,0}\right\|
\le\frac1{m(1+m)^{\min(t,N-t)}}.}
\tag{5}
\]

The block norm in (5) includes the complete spatial lattice and all
colors and spinor positions on both slices. It is not a bound with
the same decay exponent for the norm of the full inverse. The latter
bound is `||D_W(m)^(-1)||<=1/m`.

For comparison with the inherited estimate, the previously proved
absolute bound was `e(t+1/m)(1+m)^(-t)` on the shorter arc. Equation
(5) improves this absolute prefactor. It does not supply the missing
comparison to the interacting separated-current signal.

## 2. Original oriented Pfaffians at positive mass

The complete Hermitian part of (1) is

\[
\operatorname{Re}D_W(m)
=mI+\frac12\sum_{\mu=0}^3(T_\mu-I)^\dagger(T_\mu-I)
\ge mI.
\tag{6}
\]

This holds for both real temporal spin structures. Hence neither
complete Wilson matrix is singular at positive mass. Its original
`gamma_5` Hermiticity implies that nonreal eigenvalues occur in
conjugate pairs; all real eigenvalues are positive by (6).
Its determinant is positive. The square of
`Pf(CD_W)/Pf(C)` is that determinant. Continuation from large positive
mass, where the normalized Pfaffian has positive leading term
`m^(6N^4)`, therefore gives

\[
\left.\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}
\right|_{\rm antiperiodic}>0,
\qquad
\left.\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}
\right|_{\rm periodic}>0.
\tag{7}
\]

No Pfaffian has been replaced by its absolute value. This argument
uses `m>0`; the original negative-mass oriented measure is not
assigned this pointwise positivity.

Factor the complete spatial block out of (1). The logarithm of the
remaining determinant is the norm-convergent series whose `k`th
term is `-1/k` times the trace of the `k`th power of the product in
braces in (4). The common spatial determinant cancels between the
two spin structures. Half this log-determinant difference is the
logarithm of the positive Pfaffian ratio in (7).

The branch can be fixed explicitly by multiplying the full temporal
hopping by a real parameter from zero to one. The Hermitian part
throughout that interpolation is bounded below by `1+m` minus that
parameter, and is strictly positive. The original `gamma_5`
Hermiticity persists. Thus the trace logarithm and the positive
oriented Pfaffian branch in (8) are the continuations of their common
spatial-block values.

Every trace is a sum of closed temporal walks. A walk changes its
sign between periodic and antiperiodic spin structure only when its
temporal winding is odd. Fewer than `N` temporal hops cannot have
nonzero winding. All `k<N` traces therefore agree exactly, including
walks which cross the chosen seam and return. The complete trace
dimension is `12N^4`. Equations (2)--(4) imply

\[
\begin{aligned}
&\left|\log
\frac{\left.\operatorname{Pf}(CD_W(m))\right|_{\rm antiperiodic}}
     {\left.\operatorname{Pf}(CD_W(m))\right|_{\rm periodic}}
\right|\\
&\quad\le12N^4\sum_{k=N}^{\infty}\frac{(1+m)^{-k}}k\\
&\quad\le\boxed{\frac{12N^3}{m(1+m)^{N-1}}}.
\end{aligned}
\tag{8}
\]

The factor `12N^4` in the middle line is the full trace dimension:
the factor two for the difference of the two traces cancels the
Pfaffian factor one half. No gauge field has been fixed in the final
bound; (8) holds uniformly at every original link configuration.

Multiplication by the unchanged positive gauge weight and integration
over every original link gives the exact partition comparison

\[
\boxed{
e^{-12N^3/[m(1+m)^{N-1}]}
\left.Z_N\right|_{\rm periodic}
\le\left.Z_N\right|_{\rm antiperiodic}
\le e^{12N^3/[m(1+m)^{N-1}]}
\left.Z_N\right|_{\rm periodic}.}
\tag{9}
\]

It holds at every `beta>0`, including `beta_N=4 log N`.
The periodic quantity is a comparison integral, not a replacement
thermal trace for the physical theory.

## 3. Original source positions and the winding remainder

Let `L<N` be the integer length of a time arc containing every
fermion row of the stated finite source product. Choose the seam
outside this arc. Moving the fermionic seam is an exact sign change
of whole time-slice fields; the source signs move with it and the
oriented measure is unchanged. The gauge links keep their original
periodic continuation.

For row positions `u,v` in that arc, a winding-sensitive temporal
walk has at least `N-L` hops. Their spatially resummed coefficients
are identical for all smaller hopping orders. The entire difference
of the two propagator blocks therefore obeys

\[
\boxed{
\left\|
\left.(D_W(m)^{-1})_{u,v}\right|_{\rm antiperiodic}
-\left.(D_W(m)^{-1})_{u,v}\right|_{\rm periodic}
\right\|
\le\frac2{m(1+m)^{N-L}}.}
\tag{10}
\]

This includes every winding number and every spatial hop. The
constant two bounds the difference of the two full tails, not only
the first winding path.

The same estimate holds for a bilinear contraction of arbitrary unit
rows whose entire supports lie in the stated arc. All lower-order
matrix entries between their supports agree, so their contraction
vanishes before order `N-L`. Contract each remaining complete tail
with those two rows and use its full operator norm. This proof incurs
no factor counting slices or row positions and makes no restriction
of the physical inverse.

The original fields in `current_and_ward.md` give the following
support lengths. The integers in the table concern fermion rows;
the original clover links remain in the source coefficients.

| Complete source product | Fermion times in one containing arc | `L` |
|---|---|---:|
| `chi`, `S_0` or `T_0` at `t`, with `chi` at `0` | `0,t` | `t` |
| centered `S_0` or `T_0`, or the complete `B_0` at `t`, with `chi` at `0` | `0,t-1,t,t+1` | `t+1` |
| complete `B_0` at both original source centers | `[-1,1]` and `[t-1,t+1]` | `t+2` |
| one original linear source evaluated at its two offsets `+3,-3`, with the unfiltered original probe | `0,t-3,t+3` | `t+3` |
| two original linear sources, each evaluated at both offsets `+3,-3` | `[-3,3]` and `[t-3,t+3]` | `t+6` |
| two complete `B_0` sources, each evaluated at both offsets `+3,-3` | `[-4,4]` and `[t-4,t+4]` | `t+8` |

Here `B_0=B-m chi` is the complete inherited mass-independent
defect. Its Wilson and product terms place fermions at the center
or an adjacent slice. Its point-split cubic term has the same time
support, since the differentiated outgoing or incoming link joins
the center to an adjacent slice. The Bianchi and force terms retain
their original coefficients and central gluino. Thus no cubic
contraction is exempted from (10).

At `3|N`, `N>=36`, `t=N/3`, every displayed `L` is strictly smaller
than `N`; even the largest has `N-L=2N/3-8>=16`. The derivative
reconstruction of PR 218 does not filter the original determinant
probe. This table keeps that probe at its original position.

An additional contact polynomial is handled with its actual full
fermion support, not with a smaller support borrowed from a different
source. The global mass insertion is treated directly in section 5;
it is not declared to lie inside a local source arc.

## 4. Complete source coefficients and normalization

Consider an ordered product `O` of `2r` of the original source rows,
each of Euclidean row norm at most one, with all its fermion times
in the arc of section 3. This is a statement about the full source
generating polynomial, not a choice of physical spinor output.
The integer `r>=1` counts its fermion pairs. The original matrix
`C` has norm one. Exact Gaussian integration gives the sum over
all pairings of the rows with the full skew inverse of `CD_W`.
There are exactly `(2r-1)!!` pairings, where this double factorial
is the product `1*3*...*(2r-1)`.

Every pairing is retained with its original sign. Equations (6)
and (10), applied after this exact expansion, give respectively

\[
\begin{aligned}
&\left|\langle O\rangle_{\mathrm{fermions}\mid U}\right|
\le\frac{(2r-1)!!}{m^r},\\
&\left|
\left.\langle O\rangle_{\mathrm{fermions}\mid U}
\right|_{\rm antiperiodic}
-\left.\langle O\rangle_{\mathrm{fermions}\mid U}
\right|_{\rm periodic}
\right|
\le\frac{2r(2r-1)!!}{m^r(1+m)^{N-L}}.
\end{aligned}
\tag{11}
\]

The normalized gauge probability densities differ pointwise by a
factor between `exp(-24N^3/[m(1+m)^(N-1)])` and its inverse:
one Pfaffian factor and the full partition normalization both enter.
Their absolute difference integrates to at most
`exp(24N^3/[m(1+m)^(N-1)])-1`. Combining this with (11) yields

\[
\boxed{\begin{aligned}
&\left|
\left.\langle O\rangle\right|_{\rm antiperiodic}
-\left.\langle O\rangle\right|_{\rm periodic}
\right|\\
&\quad\le\frac{(2r-1)!!}{m^r}
\left[
\frac{2r}{(1+m)^{N-L}}
+\exp\!\left(\frac{24N^3}{m(1+m)^{N-1}}\right)-1
\right].
\end{aligned}}
\tag{12}
\]

The row restriction to norm at most one only states the homogeneous
inequality. For the original finite source polynomial, multiply each
term by uniform suprema over the original compact link space of its
actual row norms and its complete gauge coefficient, then sum the
resulting bounds. Alternatively those absolute coefficient weights
must be retained inside the full integral. All original signed terms
remain in the left side, with the full spinor index `a` unexpanded.
The complete coefficient sum for the cubic source is not evaluated
as a numerical constant in this note. Equations (11)--(12) are
homogeneous coefficientwise bounds, not a replacement of that cubic
source by a linear source.

Linear-linear, cubic-linear and cubic-cubic coefficients contain
two, four and six gluino fields. Their global mass insertions have
four, six and eight fields. The local-arc bound (12) is not applied
to a globally summed mass insertion with its support omitted;
the full mass response is bounded directly in (18).

For two independent full histories with ordered source products
`O_1,O_2`, fermion pair counts `r_1,r_2`, and support lengths
`L_1,L_2`, the corresponding bound is

\[
\boxed{\begin{aligned}
&\left|
\left.\langle O_1\rangle\langle O_2\rangle
\right|_{\rm antiperiodic}
-\left.\langle O_1\rangle\langle O_2\rangle
\right|_{\rm periodic}\right|\\
&\ \le\frac{(2r_1-1)!!(2r_2-1)!!}{m^{r_1+r_2}}
\left[
\frac{2r_1}{(1+m)^{N-L_1}}
+\frac{2r_2}{(1+m)^{N-L_2}}
+\exp\!\left(\frac{48N^3}{m(1+m)^{N-1}}\right)-1
\right].
\end{aligned}}
\tag{13}
\]

The two measures in this display are product measures on two
independent original gauge histories. In particular, products in
`s_2 tau_1-s_1 tau_2` and `c_1 tau_2-c_2 tau_1` are not replaced
by single-history correlations. The two distinct Pfaffians and
both partition normalizations generate the exponential in (13).

For the actual original linear sources, the inherited complete local
row norms are `12,12,6` for `chi,S_0,T_0`; their spatial sums acquire
the factor `N^(3/2)`. Each original spinor trace has norm at most
four. At `t=N/3`, (5) therefore gives the following fully evaluated
conditional bounds, at either spin structure:

\[
\begin{aligned}
|c_i(m;U)|&\le\frac{576N^{3/2}}{m(1+m)^t},\\
|s_i(m;U)|&\le\frac{576N^{3/2}}{m(1+m)^{t-1}},\\
|\tau_i(m;U)|&\le\frac{288N^{3/2}}{m(1+m)^{t-1}},
\qquad i=1,2.
\end{aligned}
\tag{13a}
\]

For a centered source the two original coefficients `1/2,-1/2`
are retained. Applying (10) separately to their two actual
positions gives direct conditional differences bounded by
`1152N^(3/2)/[m(1+m)^(N-t)]` for `c_i`,
`1152N^(3/2)/[m(1+m)^(N-t-1)]` for `s_i`, and
`576N^(3/2)/[m(1+m)^(N-t-1)]` for `tau_i`.

Before bounding the numerator, retain its exact original
electric-electric cancellation:

\[
s_2\tau_1-s_1\tau_2
=(\partial_0^c c_1)\tau_1-(\partial_0^c c_2)\tau_2.
\tag{13b}
\]

The centered `c_i` source has the same complete row bound as `s_i`
in (13a). Applying the two-history argument with the propagation
factors in (13a) still present gives two actual absolute enclosures:

\[
\boxed{\begin{aligned}
&\left|
\left.(s_2\tau_1-s_1\tau_2)\right|_{\rm antiperiodic}
-\left.(s_2\tau_1-s_1\tau_2)\right|_{\rm periodic}
\right|\\
&\quad\le\frac{331776N^3}{m^2}
\left\{\frac4{(1+m)^{N-2}}
+\frac{\exp[48N^3/(m(1+m)^{N-1})]-1}
 {(1+m)^{2t-2}}\right\},\\[3pt]
&\left|
\left.(c_1\tau_2-c_2\tau_1)\right|_{\rm antiperiodic}
-\left.(c_1\tau_2-c_2\tau_1)\right|_{\rm periodic}
\right|\\
&\quad\le\frac{331776N^3}{m^2}
\left\{\frac4{(1+m)^{N-1}}
+\frac{\exp[48N^3/(m(1+m)^{N-1})]-1}
 {(1+m)^{2t-1}}\right\}.
\end{aligned}}
\tag{13c}
\]

Here `331776=2*576*288`. In the first bound, each direct term
has exponent `(N-t-1)+(t-1)=N-2`. In the second it has either
`(N-t)+(t-1)` or `t+(N-t-1)`, both equal to `N-1`.
The other factors in (13c) come from the complete joint normalized
density. Every amplitude on either side is a fully integrated
amplitude; the two source histories remain independent. These
inequalities evaluate a boundary error budget, not either periodic
or antiperiodic signed center.
In the inherited raw-polynomial notation their left sides compare
`P/Z_N^2=s_2 tau_1-s_1 tau_2` and
`widehat_delta/Z_N^2=c_1 tau_2-c_2 tau_1`, with each spin structure
using its own complete partition function.

## 5. Complete connected mass response

The original source rows of `chi,S_0,T_0,B_0` have no explicit
mass derivative. The exact response is the inherited identity

\[
\begin{aligned}
\partial_m\langle O\rangle
&=-\langle O\Sigma\rangle+\langle O\rangle\langle\Sigma\rangle,
&\Sigma=\frac12\sum_x\lambda_x^TC\lambda_x,\\
\partial_mD_W(m)^{-1}&=-D_W(m)^{-2},
&\partial_m\log\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}
&=\frac12\operatorname{Tr}D_W(m)^{-1}.
\end{aligned}
\tag{14}
\]

The trace in (14) runs over all original sites, colors and spinor
positions. No global insertion has been localized or dropped.
Differentiating each term of the convergent series (4) inserts an
extra inverse spatial block at each of its `k+1` positions.
Its differentiated norm is at most `(k+1)(1+m)^(-k-2)`.
Its time support is unchanged. Direct summation gives

\[
\boxed{\begin{aligned}
&\left\|
\partial_m\left[
\left.(D_W(m)^{-1})_{u,v}\right|_{\rm antiperiodic}
-\left.(D_W(m)^{-1})_{u,v}\right|_{\rm periodic}
\right]\right\|\\
&\quad\le2\sum_{k=N-L}^{\infty}(k+1)(1+m)^{-k-2}\\
&\quad=\frac{2[1+(N-L+1)m]}
 {m^2(1+m)^{N-L+1}}.
\end{aligned}}
\tag{15}
\]

This differentiates the exact operator series, not an already proved
upper bound. For a diagonal block the winding onset is `N`.
Taking the complete trace in (14) consequently gives

\[
\boxed{
\left|\partial_m\log
\frac{\left.\operatorname{Pf}(CD_W(m))\right|_{\rm antiperiodic}}
     {\left.\operatorname{Pf}(CD_W(m))\right|_{\rm periodic}}
\right|
\le\frac{12N^4}{m(1+m)^N}.}
\tag{16}
\]

Each individual Pfaffian mass score has modulus at most `6N^4/m`.
The derivative of a conditional `2r`-row coefficient has modulus
at most `r(2r-1)!!/m^(r+1)`. Applying (10) and (15) to every
pairing and every ordered derivative placement gives

\[
\begin{aligned}
&\left|\partial_m
\left[
\left.\langle O\rangle_{\mathrm{fermions}\mid U}
\right|_{\rm antiperiodic}
-\left.\langle O\rangle_{\mathrm{fermions}\mid U}
\right|_{\rm periodic}
\right]\right|\\
&\quad\le\frac{2r(2r-1)!!}{m^{r+1}(1+m)^{N-L}}
\left[r+\frac{(N-L)m}{1+m}\right].
\end{aligned}
\tag{17}
\]

The full normalized response contains both the conditional derivative
and its covariance with the complete mass score. To make all
normalization terms explicit, (11), (16), (17) and the density
comparison used in (12) give

\[
\boxed{\begin{aligned}
&\left|\partial_m
\left[\left.\langle O\rangle\right|_{\rm antiperiodic}
-\left.\langle O\rangle\right|_{\rm periodic}\right]\right|\\
&\ \le\frac{(2r-1)!!}{m^{r+1}}
\left\{
\frac{2r}{(1+m)^{N-L}}
 \left[r+\frac{(N-L)m}{1+m}\right]
+\frac{24rN^4}{(1+m)^{N-L}}
+\frac{24N^4}{(1+m)^N}\right.\\
&\hspace{63pt}\left.
+(r+18N^4)
 \left[\exp\!\left(\frac{24N^3}{m(1+m)^{N-1}}\right)-1\right]
\right\}.
\end{aligned}}
\tag{18}
\]

For completeness, the covariance estimate behind (18) is obtained
by first changing the source coefficient, then changing its mass
score, then changing the normalized measure. The first two changes
are bounded by twice the source difference times `6N^4/m` and
twice `(2r-1)!!/m^r` times (16). The last covariance change has
three normalized expectations: its product expectation and its two
mean factors. They give the coefficient `18N^4`. The independent
conditional derivative contributes the remaining `r`. This accounts
for the full connected subtraction in (14).

For the original `B=B_0+m chi`, append its exact explicit derivative
`chi` and apply (12) to that term. For a product of integrated
amplitudes, differentiate each factor on its own original history;
the resulting connected terms do not share a gauge field.

The PR 218 joint enclosure also divides by the original interacting
current `c_2(t)`. Its extra quotient contacts remain exact:

\[
\begin{aligned}
\partial_m\left(\frac{c_i}{c_2}\right)
&=\frac{\partial_m c_i}{c_2}
 -\frac{c_i\,\partial_m c_2}{c_2^2},\\
\partial_m\left(\frac{s_i}{c_2}\right)
&=\frac{\partial_m s_i}{c_2}
 -\frac{s_i\,\partial_m c_2}{c_2^2},\\
\partial_m\left(\frac{\tau_i}{c_2}\right)
&=\frac{\partial_m\tau_i}{c_2}
 -\frac{\tau_i\,\partial_m c_2}{c_2^2},\\
\partial_m\left(\frac{s_2\tau_1-s_1\tau_2}{c_2^2}\right)
&=\frac{(\partial_m s_2)\tau_1+s_2\partial_m\tau_1
 -(\partial_m s_1)\tau_2-s_1\partial_m\tau_2}{c_2^2}
 -\frac{2(s_2\tau_1-s_1\tau_2)\partial_m c_2}{c_2^3},\\
\partial_m\left(\frac{c_1\tau_2-c_2\tau_1}{c_2^2}\right)
&=\frac{(\partial_m c_1)\tau_2+c_1\partial_m\tau_2
 -(\partial_m c_2)\tau_1-c_2\partial_m\tau_1}{c_2^2}
 -\frac{2(c_1\tau_2-c_2\tau_1)\partial_m c_2}{c_2^3}.
\end{aligned}
\tag{18a}
\]

Each derivative on the right is the complete response (14), with
its own partition subtraction. No small bound for these extra
current denominators is proved here.

## 6. Complete connected coupling response

The original gauge action is

\[
S_W=2\sum_p(2-\operatorname{tr}_{\mathbf2}U_p),
\qquad 0\le S_W/4\le12N^4.
\tag{19}
\]

There are `6N^4` original unoriented plaquettes, and each summand
of `S_W` lies between zero and eight. At fixed canonical mass the
Pfaffian does not depend explicitly on `beta`; the gauge density
is exactly `exp(-beta S_W/4)`. Thus the complete response is

\[
\boxed{
\partial_\beta\langle O\rangle
=\langle\partial_\beta O\rangle
-\frac14\langle O S_W\rangle
+\frac14\langle O\rangle\langle S_W\rangle.}
\tag{20}
\]

For a source with no explicit coupling coefficient, (11), (19) and
the three expectation changes in this covariance yield

\[
\boxed{\begin{aligned}
&\left|\partial_\beta
\left[\left.\langle O\rangle\right|_{\rm antiperiodic}
-\left.\langle O\rangle\right|_{\rm periodic}\right]\right|\\
&\quad\le\frac{(2r-1)!!}{m^r}
\left\{
\frac{48rN^4}{(1+m)^{N-L}}
+36N^4\left[
 \exp\!\left(\frac{24N^3}{m(1+m)^{N-1}}\right)-1\right]
\right\}.
\end{aligned}}
\tag{21}
\]

For the complete Ward source, its original cubic coefficient is
`g^2/4=1/beta`; its explicit derivative is `-1/beta^2` multiplying
that same complete cubic polynomial. This term remains in the
first expectation in (20) and receives its own bound from (12).
No cubic contraction, clover response or normalization contact is
discarded. The formula also applies termwise to the independent
products defining the original Ward numerator and determinant.
Replacing every `partial_m` in (18a) by `partial_beta` gives the
additional complete current-normalization contacts for (20).

## 7. Exact asymptotic scope at the prescribed trajectory

For a fixed positive admissible mass and a fixed finite original
source list, every displayed spin-structure difference budget tends
to zero when its source arc leaves a positive fraction of the time
circle and its full coefficient bounds grow at most polynomially
in `N`. This includes the original linear and cubic source degrees,
their full first responses and their two-history products at the
cut and offsets in section 3. It does not assert convergence of an
individual absolute coefficient bound in (11), or a result for an
unrestricted source degree growing with volume. At the positive cap
the Pfaffian exponent in (8) is exactly

\[
\boxed{31104N^3\left(\frac{2592}{2593}\right)^{N-1}.}
\tag{22}
\]

For each nonnegative integer `j`,

\[
\lim_{N\to\infty}
N^j\left(\frac{2592}{2593}\right)^N=0.
\tag{23}
\]

For example, the ratio of consecutive terms is
`(2592/2593)(1+1/N)^j`, which is eventually bounded by a fixed
number strictly below one. This proves (23) and the convergence
of (22) and of all polynomially weighted response budgets above.
All estimates hold without a coupling-dependent constant and hence
also at the actual `beta_N=4 log N`.

There is no uniform estimate down to `m=0` in these formulas. For
a varying positive `m_N`, the displayed budgets themselves must be
shown to tend to zero. At negative mass this temporal Neumann
argument does not converge in the stated uniform norm and supplies
no corresponding comparison.

The periodic comparison retains the full Wilson breaking source.
It does not imply supersymmetric Ward cancellation, an
electric/magnetic rotation identity at a fixed temporal separation,
or a sign for the surviving mixed pairing. The new bounds are not
relative to `N^3Z_Nc_2(t)` or to the physical response determinant.
The separate acceptance calculation compares them to an available
explicit absolute current anchor and shows why those particular
bounds do not close that relative estimate.

No actual mass has been shown here to satisfy both

\[
\delta_N(m_N)\ne0,
\qquad N\mathfrak m_N(m_N)\longrightarrow0,
\qquad g_N^2=\frac1{\log N}.
\tag{24}
\]

The score and acceptance criteria remain unchanged. The adjacent
verifier tests exact matrix, winding, source-count and response
algebra. Its complete `3 x 1 x 1 x 1` lattice at `m=1/2` is a
method check outside the physical mass cap; it evaluates no physical
`N=36` integral and certifies no tuned family. The analytic argument
above, rather than that fixture, proves the stated all-volume bounds.

## Immutable source pins

`source_registry.json` gives the input repository paths, Git blob
identities and SHA-256 digests. The copied inputs are byte exact.

1. `inputs/current_and_ward.md`: original Wilson matrix, oriented
   measure, complete currents, full cubic Ward source and contacts.
2. `inputs/complete_integrated_mass_response.md`: full original
   current rows, oriented Pfaffian score and normalized mass response.
3. `inputs/full_signed_current_enclosure.md`: PR 218 physical joint
   enclosure, original unfiltered probe and all coarse placements.
4. `inputs/massive_rough_current_transport.md`: inherited absolute
   massive transport bound and the unresolved relative normalization.
5. `inputs/original_cut_block_response.md`: evaluated complete
   original linear source rows and full spinor trace constants.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/coarse_mass_35`.
