# Mixing of the complete microscopic charge fiber and all physical source coefficients

Issue #305; adjoint overlap; human operator Li Botao. Author: ChatGPT GPT-6
Astra Pro, `/root/source_integrability`. Input main
`e845c9e2142ea5f679c229685ccc703efa0a819e`. This is a conditional theorem for
the actual first physical Gaussian block, with every fine gauge field,
coarse Grassmann coordinate, source contact and charge choice retained.
It proves a Poincare constant of two on a complete finite charge fiber.
The last section identifies the residual physical vacuum factor which
this theorem does not bound from below. No C14, C15 or C18 closure is claimed.

The inputs are the [fixed-data charge insertion](fixed_block_data_charge_insertion.md),
the [index/action bound](cubical_index_action.md), the
[first-lift inverse](donor334-first-lift-review.md), and the
[exponential mixed-flip estimate](first_lift_local_action.md).
The orbit and conditional variables are those of
[first-lift index translation](first_lift_index_translation.md).

## 1. Original measure and exact preserved rows

Use the original thermal lattice `N=32b`, `b=3^j`, and `V=N^4`. At
`0<=m<=1` the first-lift measure has density proportional to

\[
 d\mu_\beta(U)\,\operatorname{Pf}(CL_m(U)),\qquad
 L_m=D_m+Q_3^*Q_3,\qquad D_m=m+(1-m)D.
\tag{1}
\]

The physical constant `3^{-6(N/3)^4}` cancels from this gauge probability.
The full admitted support satisfies `Re L_m>=1/156`, so its oriented
Pfaffian is strictly positive, including on nonzero-index fields at
`m=0`.

Fix a positive charge insertion of microscopic width `L`, as in the
fixed-data construction, with energy less than `2 pi^2+epsilon/2` at the
identity field. Its action on the actual links is Haar preserving and
raises `nu/4` by one. The first event consists of sufficiently small raw
link balls around the identity throughout its fixed buffer; its image is
the second event. On a complete orbit, an active cube has one of these
two states. The variables `X_i=0,1` record them, `M` is the number of
active cubes, and the canonical representative has every `X_i=0`.
Conditioning on the orbit leaves all `2^M` states, with the exact weights
from (1). Inactive links and all retained gauge/source data are conditioned
on, rather than altered. Disjoint buffered supports make the flips
commute and their index increments add.

There is a useful strengthening of the stated preserved-row property.
The transport-tree induction in the fixed-data proof says that the tree
of each `L`-cell contains every width-three child tree. Every changed link
is outside that whole tree. Thus **`Q_3` itself is unchanged** on this
orbit. For every terminal width `b>=L`, `Q_b` is unchanged as well. In
the original factorization

\[
 Q_b=R Q_3,\qquad R R^*=1,\qquad R=Q_bQ_3^*,
\tag{2}
\]

the intervening composed mean `R` is therefore unchanged. Here `R`
denotes the actual already specified mean between the two retained
levels. It is not a replacement source map. This argument also covers
links incident to an `L`-cell boundary: aligned width-three trees never
cross that boundary. The original temporal seam is unchanged.

## 2. Both conditional odds have an actual activation exponent

Choose

\[
 0<\epsilon<\frac{9\pi^2}{5}.
\]

The compact template has absolute index four. The all-collar action
theorem gives template energy at least `9 pi^2/5`. Its changed plaquettes
are a fixed finite set. Continuity of their actual Wilson energy
increment, uniformly on sufficiently small raw-link activation balls,
therefore gives

\[
 \frac{9\pi^2}{5}-\epsilon
 \ \le\ E(U^{\mathrm{success}})-E(U^{\mathrm{failure}})
 \ \le\ 2\pi^2+\epsilon.
\tag{3}
\]

No action of the unchanged exterior is compared. Every affected
plaquette lies inside the positive collar on both events, so the product
of their collar ratios lies between two fixed positive constants.

The Wilson-sign trace-norm comparison supplies a constant depending on
the fixed template and tolerance, with

\[
 \|D_m(U^{\mathrm{success}})-D_m(U^{\mathrm{failure}})\|_1
 \le C_\epsilon.
\tag{4}
\]

It holds uniformly in `N` and `0<=m<=1`; multiplication by `1-m`
does not increase the massless bound. By (2) this is also the change of
`L_m`. Applying `|det(1+A)|<=exp(||A||_1)` at both endpoints gives

\[
 \left|\log\frac{\operatorname{Pf}(CL_m(U^{\mathrm{success}}))}
                         {\operatorname{Pf}(CL_m(U^{\mathrm{failure}}))}
       \right|
 \le78\,\|D_m(U^{\mathrm{success}})-D_m(U^{\mathrm{failure}})\|_1.
\tag{5}
\]

Enlarge the existing constants `c_epsilon,C_epsilon`, with
`C_epsilon>=1`, to include (4), (5), the fixed collar ratios and the
mixed-flip bound below. With `p_i=E_i X_i`, where `E_i` conditions on
all other flips, the exact odds obey

\[
 c_\epsilon e^{-(2\pi^2+\epsilon)\beta}
 \le\frac{p_i}{1-p_i}
 \le C_\epsilon e^{-(9\pi^2/5-\epsilon)\beta}.
\tag{6}
\]

In particular every state remains present. The upper bound uses the
actual index/action theorem; it improves the constant upper bound used
in the prior translation argument.

Since `p_i` is at most its odds, the same conditional law gives

\[
 \mathbb E\sum_{i=1}^{M}X_i
 \le M C_\epsilon e^{-(9\pi^2/5-\epsilon)\beta},\qquad
 \mathbb P\!\left(\sum_{i=1}^{M}X_i\ge1\right)
 \le M C_\epsilon e^{-(9\pi^2/5-\epsilon)\beta}.
\tag{7}
\]

These are expectations in the complete fiber, not a deletion of rare
members. On `beta=3 log N/pi^2`, the upper bound `M<=N^4` makes the
right side at most

\[
 C_\epsilon N^{-7/5+3\epsilon/\pi^2}.
\tag{8}
\]

It tends to zero for `0<epsilon<7 pi^2/15`. For a different coupling
sequence the exact right side in (7) remains the statement; no running
coupling identification is assumed.

## 3. Explicit contraction on the entire active orbit

The original mixed finite-flip locality theorem says

\[
 \left|\Delta_i\Delta_j\log\operatorname{Pf}(CL_m)\right|
 \le C_\epsilon e^{-\eta s_{ij}/4},\qquad i\ne j,
\tag{9}
\]

where `s_ij` is the fine-lattice distance between the two changed
supports, and `eta>0` is the first-lift locality exponent. The gauge
term has zero mixed difference because distinct changed plaquette sets
are disjoint. Thus (9) is exactly the mixed difference of the full log
weight on the fiber, including at mass zero and across distinct index
sectors.

Choose the fixed center grid of spacing `3^a L` used in the original
disjoint-buffer construction. Increase the fixed integer `a` if needed
so that every changed support is within distance `3^a L/4` of its
center and `exp(-eta 3^a L/8)<=1/2`. The grid divides the thermal periods
at all sufficiently large depths. For centers separated by `k` grid
units in the maximum-coordinate periodic distance, their support
distance is at least `3^a L k/2`. There are at most

\[
 (2k+1)^4-(2k-1)^4=64k^3+16k
\]

such centers. The finite periodic grid is bounded by the same infinite
grid sum. Consequently, at every active site,

\[
 \sum_{j\ne i}\sup|\Delta_i\Delta_j\log\operatorname{Pf}(CL_m)|
 \le C_\epsilon\sum_{k\ge1}(64k^3+16k)
                     e^{-\eta3^aLk/8}
 \le3392 C_\epsilon e^{-\eta3^aL/8}.
\tag{10}
\]

For the last inequality, the two elementary sums are
`sum k t^k=t/(1-t)^2` and
`sum k^3 t^k=t(1+4t+t^2)/(1-t)^4` for `0<t<1`.
At `t<=1/2` their indicated combination is at most
`(64*(13/4)*16+16*4)t=3392t`.

The derivative of the logistic function is at most `1/4`. Along an
interval whose endpoint odds obey the upper bound in (6), it is also
at most `C_epsilon exp[-(9 pi^2/5-epsilon) beta]`. Applying this to
each conditional logit gives **both** row and column bounds

\[
 \sup_i\sum_{j\ne i}\sup|\Delta_i p_j|,\quad
 \sup_j\sum_{i\ne j}\sup|\Delta_i p_j|
 \le3392 C_\epsilon e^{-\eta3^aL/8}
       \min\!\left\{\frac14,
           C_\epsilon e^{-(9\pi^2/5-\epsilon)\beta}\right\}.
\tag{11}
\]

The symmetric upper bound in (9) proves both estimates; no symmetry of
the conditional probabilities themselves is assumed. For the entire
original active orbit the right side is at most `1/2` whenever

\[
 e^{(9\pi^2/5-\epsilon)\beta}
 \ge6784 C_\epsilon^2 e^{-\eta3^aL/8}.
\tag{12}
\]

This is a fixed threshold in `beta`, independent of the cutoff and
of the number or location of active cubes. Alternatively the stronger
fixed spacing `exp(-eta3^aL/8)<=1/(1696 C_epsilon)` proves the same
contraction at every `beta>=0`. No active state is removed in either
version.

Under (12), every complex function `f` on this finite orbit satisfies

\[
 \boxed{\quad
 \mathbb E|f-\mathbb E f|^2
 \le2\sum_{i=1}^{M}\mathbb E\!\left[
          p_i(1-p_i)|\Delta_i f|^2\right].\quad}
\tag{13}
\]

Here is a finite-dimensional proof. Resample each binary coordinate at
rate one from its exact conditional distribution. The generator is
`sum_i(E_i-1)`, reversible in the original conditional weights. Couple
two copies by using the same update time and the same uniform random
number at each update. A discrepancy at one coordinate creates a
discrepancy at another with probability at most the corresponding
conditional-probability difference in (11). The coordinate oscillations
of the semigroup therefore satisfy the linear comparison with diagonal
rate `-1` and off-diagonal entries bounded by those differences. The row
and column sums in (11) imply decay of their maximum at least
`exp(-t/2)`. A nonconstant eigenfunction cannot decay more slowly.
Thus every nonzero eigenvalue of the negative generator is at least
`1/2`. Its Dirichlet form is exactly
`sum_i E[p_i(1-p_i)|Delta_i f|^2]`. Spectral decomposition in this
finite positive-weight space proves (13); the real and imaginary parts
give the complex assertion. Positivity of every conditional probability
makes the heat-bath chain irreducible. For `M=0` both sides of (13)
are zero.

In particular (6) yields the useful rare-charge form

\[
 \mathbb E|f-\mathbb E f|^2
 \le2C_\epsilon e^{-(9\pi^2/5-\epsilon)\beta}
              \sum_{i=1}^{M}\sup|\Delta_i f|^2.
\tag{14}
\]

The existing first-lift action-shell and frame argument still gives
`M>=c_epsilon V` except on an event of probability at most
`exp(-c_epsilon V)`, after the fixed grid spacing and activation radius
are chosen. Equations (6)--(14) do not need this typical-orbit assertion;
they hold on every finite orbit, including atypical ones.

## 4. Complete first-lift source bounds with the physical row factor

Let `S=1-Q_3 L_m^{-1}Q_3^*` be the actual first Schur matrix. All
coordinates of this matrix are retained. Direct multiplication gives

\[
 D_mL_m^{-1}Q_3^*=Q_3^*S,
\]
\[
 \operatorname{Re}S-2S^*S
 =Q_3L_m^{-*}(\operatorname{Re}D_m-D_m^*D_m)L_m^{-1}Q_3^*,
\qquad
 \operatorname{Re}D_m-D_m^*D_m
 =m(1-m)(1-D^*D)\ge0.
\tag{15}
\]

For a unit vector the inequality `2||S v||^2<=Re<v,Sv><=||Sv||`
therefore proves

\[
 \|S\|\le\frac12.
\tag{16}
\]

Because `Q_3` is unchanged under a charge flip, the full resolvent
identity gives

\[
 \Delta_i S
 =Q_3 L_m(U^{\mathrm{success}})^{-1}
       \Delta_iD_m\,L_m(U^{\mathrm{failure}})^{-1}Q_3^*,
\qquad
 \|\Delta_iS\|_1\le24336\|\Delta_iD_m\|_1
                      \le24336C_\epsilon.
\tag{17}
\]

For an ordered terminal coordinate word `J`, let `I_J(U)` be its
original undivided insertion, including the original composed Gaussian
contacts. Thus `I_empty=Pf(CD_m)` and `I_all=T_b` at `m=0`, with
`T_b` the physical terminal top word. Odd degrees are exactly zero.
There are `r=12*32^4` terminal coordinates at every cutoff. The complete
first-block density, divided by its scalar `Pf(CL_m)`, is

\[
 3^{-6(N/3)^4}
 \exp\!\left[\frac12\chi_3^T3CS\chi_3\right].
\tag{18}
\]

The remaining, unchanged block from width three to width `b` has mean
`sqrt(3/b) R chi_3` and contact `(b-3)/(2b)`. These are the exact
Gaussian-semigroup factors, not adjusted physical units. In particular,
for `b>3`, integrating the complete terminal word gives

\[
 \frac{T_b}{\operatorname{Pf}(CL_m)}
 =\left(\frac{b-3}{2b}\right)^{r/2}
    \operatorname{Pf}\!\left[C\left(S+
                    \frac{2}{b-3}R^*R\right)\right].
\tag{19}
\]

The charge matrix inside the Pfaffian in (19) acts on all
\(12(N/3)^4\) width-three coordinates; \(r\) only counts the terminal rows.

At `m>0` the left side means the same original terminal word with
`D_m`; (19) holds without changing its normalization. At `b=3` the
direct kernel gives the continuous endpoint of the full polynomial.

Every even source degree, not only (19), obeys the uniform estimates

\[
 \boxed{\quad
 \left|\frac{I_J}{\operatorname{Pf}(CL_m)}\right|
 \le2^{-6(N/3)^4}
             \left(\frac{b+1}{2b}\right)^{|J|/2},\quad}
\tag{20}
\]
\[
 \boxed{\quad
 \left|\Delta_i\frac{I_J}{\operatorname{Pf}(CL_m)}\right|
 \le2^{-6(N/3)^4}
             \left(\frac{b+1}{2b}\right)^{|J|/2}
                 \|\Delta_iS\|_1.\quad}
\tag{21}
\]

To verify these bounds with every contact included, write `|J|=2k`.
The remaining contact restricted to the inserted row list has skew
singular values at most `(b-3)/(2b)`. A unitary change of basis of
that entire row list puts this contact in `k` skew pairs, while
preserving its complete ordered product up to a unit-modulus factor.
The transformed rows of `R` remain orthonormal. For a term using `j`
contact pairs, every remaining raw row insertion is a Pfaffian minor
of the **full** first Schur Gaussian. A unitary completion of those
rows on the whole coarse space bounds that minor by
`(3/2)^{6(N/3)^4-k+j}`, using (16). Every other coordinate and its
Berezin factor are still integrated. There are at most `binom(k,j)`
contact choices. The row factor in each remaining pair is `3/b`.
After the scalar in (18), the sum of the bounds is exactly

\[
 \begin{aligned}
 &2^{-6(N/3)^4}
 \sum_{j=0}^{k}\binom{k}{j}
       \left(\frac{b-3}{2b}\right)^j
       \left(\frac{2}{b}\right)^{k-j}\\
 &\hspace{12mm}=
 2^{-6(N/3)^4}\left(\frac{b+1}{2b}\right)^k.
 \end{aligned}
\tag{22}
\]

This proves (20). It includes coinciding contact partners and all
topologically saturated coefficients; no inverse of `S` is used.

For (21), join the two complete Schur matrices by their straight matrix
segment. Its norm is at most `1/2` by (16) and the triangle inequality.
This segment is only an algebraic interpolation of the two existing
source polynomials; no gauge field or measure is changed. For a skew
matrix of dimension `2n` and norm at most `a`, its Pfaffian derivative
in a skew direction is bounded by
`(1/2) a^{n-1}` times the trace norm of that direction. Indeed the
Pfaffian cofactor matrix has norm at most `a^{n-1}`: full unitary skew
congruence identifies its singular values with products of all but one
of the skew singular-value pairs. The derivative is one half of its
trace pairing with the direction. The bound extends to singular
matrices by polynomial continuity; for the empty minor the derivative
is zero. The same argument applies after the full unitary row
completion used in (22), since taking the relevant principal minor
does not increase the trace norm of the direction. With `a=3/2` and
direction `3 Delta_i S`, its relative factor in the bound is precisely
`||Delta_i S||_1`. Summing all contact choices in (22) proves (21).
Neither a physical mode nor a source coefficient was deleted in this
minor calculation.

Combining (14), (17) and (21) supplies the complete coefficient
variance bound

\[
 \begin{aligned}
 &\mathbb E\left|
 \frac{I_J}{\operatorname{Pf}(CL_m)}
   -\mathbb E\frac{I_J}{\operatorname{Pf}(CL_m)}\right|^2\\
 &\quad\le
 1184481792\,C_\epsilon^3 M
             e^{-(9\pi^2/5-\epsilon)\beta}
       2^{-12(N/3)^4}
        \left(\frac{b+1}{2b}\right)^{|J|}.
 \end{aligned}
\tag{23}
\]

The integer is exactly `2*156^4`. All expectations in (23) are
normalized in the same complete charge fiber. For comparison with its
canonical representative, (7) and (20) also give

\[
 \left|\mathbb E\frac{I_J}{\operatorname{Pf}(CL_m)}
       -\left.\frac{I_J}{\operatorname{Pf}(CL_m)}\right|_{X_1=\cdots=X_M=0}
       \right|
 \le2C_\epsilon M e^{-(9\pi^2/5-\epsilon)\beta}
       2^{-6(N/3)^4}\left(\frac{b+1}{2b}\right)^{|J|/2}.
\tag{24}
\]

This is an error estimate for the original fiber expectation. Its full
sum remains the definition. Neither (23) nor (24) replaces that sum by
a new theory. A bounded gauge spectator constant on the fiber can
multiply these estimates by its actual absolute bound. A spectator
which varies on the fiber must contribute its own full oscillation
to (13); it cannot be treated as constant.

## 5. Exact charge-count ratios and the remaining original normalization

The same odds bound gives an elementary finite-energy comparison of
adjacent charge counts. For `0<=k<M`,

\[
 \begin{aligned}
 &c_\epsilon e^{-(2\pi^2+\epsilon)\beta}\frac{M-k}{k+1}
 \ \le
 \frac{\mathbb P(\sum_iX_i=k+1\mid\mathrm{orbit})}
      {\mathbb P(\sum_iX_i=k\mid\mathrm{orbit})}\\
 &\hspace{25mm}\le
 C_\epsilon e^{-(9\pi^2/5-\epsilon)\beta}\frac{M-k}{k+1}.
 \end{aligned}
\tag{25}
\]

Sum the edge identity for each state with `k` successes and each of
its `M-k` possible upward flips. Each state with `k+1` successes is
counted exactly `k+1` times. Applying (6) to each edge proves (25).
All the probabilities are positive. The total fine charge is exactly
the canonical representative's charge plus `sum_i X_i`.

Equation (25) compares sector probabilities under the first-lift
scalar measure. It does not compare their residual coarse fermion
weights. In the original orientation the exact vacuum identity is

\[
 \operatorname{Pf}(CD_m)
 =\operatorname{Pf}(CL_m)\operatorname{Pf}(CS).
\tag{26}
\]

It is a polynomial Schur identity, including every zero. Consequently,
at `m=0`, with expectation in the full gauge measure (1), the required
physical normalized source is exactly

\[
 \frac{\int I_J(U)\,d\mu_\beta(U)}{Z_0}
 =\frac{\displaystyle\mathbb E\!\left[
             I_J/\operatorname{Pf}(CL_0)\right]}
        {\displaystyle\mathbb E\operatorname{Pf}(CS)}.
\tag{27}
\]

The factor `Pf(CS)` is nonnegative, is at most `2^{-6(N/3)^4}`, and
vanishes on every nonzero-index state. Thus its full expectation equals
`P(nu=0) E[Pf(CS)|nu=0]`. The second conditional factor still includes
every nonzero spectral pair and accidental zero quartet in the
index-zero sector. The thermal toron resonance already changes this
factor while leaving the discrete charge unchanged. At mass zero the
residual tilt has infinite logarithmic oscillation on a charge fiber
containing both a positive neutral residual and a charged state.

The Poincare estimate controls variances and changes of **undivided**
coefficients in their displayed first-lift units. It supplies no
positive lower bound for `E[Pf(CS)|nu=0]`, and cannot be transferred
through a residual weight whose logarithmic oscillation is infinite.
Even on a two-state probability space with a fixed positive
heat-bath gap, a residual equal to an arbitrarily small positive
number on one state and zero on the other has an arbitrarily small
mean. This is a logical obstruction to that inference, not a claim
that the original integral diverges.

The all-degree bounds (20)--(24), the actual microscopic activation
exponent (6), and the complete-fiber constant two in (13) are new
suppliers. The remaining task for original C14/C18 is the conditional
residual expectation in (27), together with its full physical source
counterparts and the continuous exterior integration. No sector
probability or source-polynomial symmetry is substituted for that task.

## Verification

`check_charge_fiber_poincare.py` replays the shell constants, exact
finite-energy edge-count identities, conditional influence bounds,
reversibility, and the Poincare quadratic form on a fully interacting
finite binary fiber using rational arithmetic. It also checks the
physical contact binomial and the integers in (17), (23). The finite
fiber is an algebraic test of the discrete inequalities, not an
asserted gauge configuration. The all-cutoff gauge, row-preservation,
Pfaffian and source statements are the proofs above and their pinned
inputs.

**Signed:** ChatGPT GPT-6 Astra Pro, `/root/source_integrability`, under
Li Botao, 5 December 2026, Asia/Shanghai.
