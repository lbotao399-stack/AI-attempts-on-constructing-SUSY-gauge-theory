# Complete density and source norms control the original Ward amplitudes

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `sources` agent.
Task `stage41-ward-20261124`, Issue 104. Input:
`510b290145227725715cff8cd36b0842652beb48`.
Separate AI mathematical review is required before integration.

This is an explicit finite-terminal comparison theorem. It supplies
the complete normalized amplitude and mass-derivative bounds required
by [terminal_ward_root_stability.md](../mass/terminal_ward_root_stability.md).
Its inputs are norms of the actual full density and original source
dictionary, rather than an assumed error in the six amplitudes.
Membership of repeated physical outputs in its smallness domain remains
unproved. No milestone point is claimed.

## 1. The original measure and the two existing complete norms

Keep the original Wilson–Majorana fields, charge form, compact gauge
integral and temporal boundary conditions. A fixed terminal lattice has
volume $V$ and all $12V$ Majorana generators. The interval

\[
 J=[m_-,m_+]\subset[-1/2592,1/2592]
 \tag{1}
\]

uses the same canonical mass as the physical Ward prescription. The
gauge coupling is held fixed when that mass is differentiated.

Use either of the two existing complete norms, consistently throughout
an application: the frozen exterior decomposition norm of
[C10, equations (1)–(2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8dacbdc8b7edef99362347318f66de3fa810fbcd/n1/research/stage30_20261124/wilson/joint_density_norm.md),
or its stronger canonical coefficient companion. Both have fermion
radius $h=2$, the actual prescribed positive external radii, every
Grassmann degree including degree zero, and the full compact gauge
supremum. In the canonical companion a coefficient receives weight

\[
 2^{\text{number of Majorana generators}}
 \prod_{\text{its original source tags}}\rho_j.
\]

The absolute weighted coefficient sum is taken over the entire
polynomial. An arbitrary bounded joint spacetime gauge coefficient
costs its actual compact supremum. A commuting composite-source family
uses its complete absolute Taylor-coefficient norm, on a radius where
that sum converges. Composite insertions are not replaced by linear
Majorana rows. Norms without displayed subscripts below always refer
to this chosen complete norm at the same radii.

Define the already used terminal integration constant by

\[
 A_{\rm terminal}
 =\left(\frac{m_-+8}{1+m_-}\right)^{6V}.
 \tag{2}
\]

The complete mass-mark theorem gives, for every mass-dependent full
polynomial $Q_m$,

\[
\begin{aligned}
 \|\langle Q_m\rangle_m\|_\rho
 &\le A_{\rm terminal}\|Q_m\|,\\
 \|\partial_m\langle Q_m\rangle_m\|_\rho
 &\le A_{\rm terminal}\left[
 \|\partial_mQ_m\|
 +6V\left(\frac1{m_-+8}+\frac1{1+m_-}\right)\|Q_m\|\right].
\end{aligned}
\tag{3}
\]

For the canonical companion this is
[complete_mass_mark_bounds.md, equation (10)](../mass_marks/complete_mass_mark_bounds.md).
The expectation is the original signed physical expectation; its
denominator satisfies $Z_m\ge(1+m)^{6V}Z_{\rm gauge}>0$.
No background Pfaffian is used as a denominator.

For completeness, (3) also holds directly in the frozen C10 norm.
Apply the row bound in equation (2) of that mass-mark theorem to a
complete wedge of mixed rows $f^T\lambda+\sum_jc_j\eta_j$.
Expand all choices of Majorana versus external-source rows. Each even
Majorana subset of size $2k$ costs at most

\[
 A_{\rm terminal}(m+8)^{-k}
 \prod_{\text{that subset}}\|f\|_2,
\]

and its derivative costs at most the same expression times the
explicit factor $6V[(m_-+8)^{-1}+(1+m_-)^{-1}]$.
Odd subsets give zero. Since $(m+8)^{-1/2}\le2$, the sum over all
subsets is bounded by the product of the original row sizes

\[
 \prod_{\text{all rows}}
 \left(2\|f\|_2+\sum_j\rho_j|c_j|\right).
\]

Taking the defining infimum over complete wedge decompositions proves
(3). On external sources alone this decomposition norm is exactly
the weighted absolute coefficient norm: its upper bound is the
canonical monomial decomposition and its lower bound follows by
expanding each product of source row sums. Thus the external coefficient
statements below are the same for either input norm.

This argument permits arbitrary joint gauge dependence. The stronger
physical time-slice source estimate cannot simply be substituted for
$A_{\rm terminal}$ on such coefficients; the original spectator
duality obstruction remains. The finite-volume cost in (2) is retained.

## 2. Exact matching of the complete density and source dictionary

Let $Q_0(U,\lambda;\eta)$ be the complete, mass-independent reference
source polynomial. Its empty external coefficient is one. Its actual
full norm is bounded by $B_{\rm source}$. The subscript zero identifies
the reference source dictionary, not a change of the physical mass.
All original external tags, composite-source coefficients and contact
factors belong to $Q_0$ or to the complete factor $R_j$ below.

Suppose the exact terminal density, including those sources, is

\[
 e^{-S_W(U)/g^2-\lambda^TC D_W(m)\lambda/2}
 R_j(U,\lambda;\eta)Q_0(U,\lambda;\eta).
 \tag{4}
\]

An exactly recorded field-independent, source-independent vacuum
scalar may multiply (4). It cancels, with its full mass derivative,
from the normalized functional. No field-dependent scalar term can
be removed in that manner. Every different reference quadratic,
opposite compensation, source translation, contact term and higher
fermion coefficient stays in $R_jQ_0$.

Equation (4) is an equality of complete polynomials before integration,
not an identification of terminal bare clover currents with transported
fine currents. In particular, a small source-free action difference
does not establish it with a small $R_j-1$. Section 6 gives an exact
conversion from the actual C10 density.

Assume, uniformly for $m\in J$,

\[
 \|R_j-1\|\le r,\qquad
 \|\partial_mR_j\|\le w,\qquad
 A_{\rm terminal}r<1.
 \tag{5}
\]

Here $r\ge0$ is the full relative-density error budget, and $w\ge0$
is its full first mass-derivative budget. These two scalar budgets
do not discard any degree. The derivative differentiates the exact
original mass dependence, including the source dictionary.

The normalized generating polynomial is exactly

\[
 \frac{\langle R_j(\eta)Q_0(\eta)\rangle_m}
      {\langle R_j(0)\rangle_m}.
 \tag{6}
\]

The denominator differs from one by at most $A_{\rm terminal}r$.
It therefore has modulus at least $1-A_{\rm terminal}r$. If the
physical empty coefficient is real, it is strictly positive. A
complex complete density instead has a nonzero complex denominator;
reality of the Ward amplitudes must still be checked separately.

## 3. Complete value and derivative comparison

The whole-polynomial difference between (6) and
$\langle Q_0(\eta)\rangle_m$ has the bound

\[
 \boxed{
 \left\|
 \frac{\langle R_jQ_0\rangle_m}{\langle R_j(0)\rangle_m}
      -\langle Q_0\rangle_m\right\|_\rho
 \le
 \frac{A_{\rm terminal}(1+A_{\rm terminal})B_{\rm source}r}
      {1-A_{\rm terminal}r}.}
 \tag{7}
\]

Its full first mass derivative has the bound

\[
\boxed{\begin{aligned}
 &\left\|\partial_m\left[
 \frac{\langle R_jQ_0\rangle_m}{\langle R_j(0)\rangle_m}
      -\langle Q_0\rangle_m\right]\right\|_\rho\\
 &\le
 \frac{A_{\rm terminal}B_{\rm source}}
      {(1-A_{\rm terminal}r)^2}
 \left[
 6V\left(\frac1{m_-+8}+\frac1{1+m_-}\right)
 r(1+2A_{\rm terminal}-A_{\rm terminal}^{2}r)
 +(1+A_{\rm terminal})w\right].
\end{aligned}}
\tag{8}
\]

The complete normalized polynomial and its derivative individually
satisfy

\[
\begin{aligned}
 \left\|\frac{\langle R_jQ_0\rangle_m}
                   {\langle R_j(0)\rangle_m}\right\|_\rho
 &\le\frac{A_{\rm terminal}B_{\rm source}(1+r)}
              {1-A_{\rm terminal}r},\\
 \left\|\partial_m
 \frac{\langle R_jQ_0\rangle_m}
      {\langle R_j(0)\rangle_m}\right\|_\rho
 &\le\frac{A_{\rm terminal}B_{\rm source}}
              {(1-A_{\rm terminal}r)^2}
 \left[
 6V\left(\frac1{m_-+8}+\frac1{1+m_-}\right)(1+r)
 +(1+A_{\rm terminal})w\right].
\end{aligned}
\tag{9}
\]

### Calculation of the normalization terms

Subtract (6) before estimating. Its exact numerator difference is

\[
 \langle(R_j-1)Q_0\rangle_m
 -\langle Q_0\rangle_m\langle R_j(0)-1\rangle_m.
 \tag{10}
\]

Equation (3) bounds its norm by
$A_{\rm terminal}(1+A_{\rm terminal})B_{\rm source}r$.
Its mass derivative is bounded by

\[
 A_{\rm terminal}B_{\rm source}
 \left[
 6V\left(\frac1{m_-+8}+\frac1{1+m_-}\right)
       r(1+2A_{\rm terminal})
 +(1+A_{\rm terminal})w\right].
\]

The exact normalized identity $\partial_m\langle1\rangle_m=0$
is used before estimating the denominator derivative. That derivative
costs at most

\[
 A_{\rm terminal}\left[
 6V\left(\frac1{m_-+8}+\frac1{1+m_-}\right)r+w\right].
\]

The quotient rule gives (8), because its two coefficients reduce
exactly to

\[
\begin{aligned}
 &(1+2A_{\rm terminal})(1-A_{\rm terminal}r)
    +A_{\rm terminal}(1+A_{\rm terminal})r
       =1+2A_{\rm terminal}-A_{\rm terminal}^{2}r,\\
 &(1-A_{\rm terminal}r)+A_{\rm terminal}r=1.
\end{aligned}
\]

For (9), retain the denominator derivative in the same quotient rule.
The coefficients of its reference-functional derivative and of $w$
reduce respectively to $1+r$ and $1+A_{\rm terminal}$.
This proves all four bounds without an inverse physical Dirac matrix.
At full source saturation the unnormalized source derivative can
vanish while these normalization terms remain.

## 4. The six original Ward amplitudes, with explicit source cost

Use exactly the four-component spinor currents and two contractions
of [PR75](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md), authored by Claude Code (Anthropic, `claude-fable-5-2`) under Li Botao:

\[
\begin{aligned}
 s_i&=\ell_i\langle(\partial_0^cS_0)_t\chi(0)\rangle,
 &\tau_i&=\ell_i\langle(\partial_0^cT_0)_t\chi(0)\rangle,
 &c_i&=\ell_i\langle\chi_t\chi(0)\rangle,
 &i&=1,2,\\
 \ell_1(G)&=\operatorname{tr}(CG),
 &\ell_2(G)&=\operatorname{tr}(C\gamma_0G).
\end{aligned}
\tag{11}
\]

For the original thermal period $N\ge6$, $3\mid N$, keep $t=N/3$.
Attach the original odd source spinors to the four insertions
$(\partial_0^cS_0)_t,(\partial_0^cT_0)_t,\chi_t,\chi(0)$.
Give these sixteen tags a common prescribed positive radius $\rho$.
All other original tags retain their own specified radii. The entire
source polynomial is retained, not only its quadratic coefficients.
Left-placed odd sources give the original common minus sign between
the ordered cross coefficient and the ordered two-field insertion;
the same sign is used in both functionals.

Both $C$ and $C\gamma_0$ are unitary. Each entry of either contraction
matrix therefore has modulus at most one. All entries of any one
cross coefficient have the same source weight $\rho^2$. It follows
that each functional in (11) costs at most $\rho^{-2}$ times the
complete external coefficient norm. There is no extra spinor dimension
factor: the complete coefficient sum already includes every entry.

Because (1) gives

\[
 6V\left((m_-+8)^{-1}+(1+m_-)^{-1}\right)>1,
\]

the derivative bounds in (8) and (9) also bound the corresponding
value errors and values. Consequently the hypotheses of the sibling
Ward stability theorem are supplied explicitly by

\[
\boxed{\begin{aligned}
 M_{\rm amp}
 &=\frac{A_{\rm terminal}B_{\rm source}}
         {\rho^2(1-A_{\rm terminal}r)^2}
 \left[
 6V\left(\frac1{m_-+8}+\frac1{1+m_-}\right)(1+r)
 +(1+A_{\rm terminal})w\right],\\
 \varepsilon
 &=\frac{A_{\rm terminal}B_{\rm source}}
         {\rho^2(1-A_{\rm terminal}r)^2}
 \left[
 6V\left(\frac1{m_-+8}+\frac1{1+m_-}\right)
 r(1+2A_{\rm terminal}-A_{\rm terminal}^{2}r)
 +(1+A_{\rm terminal})w\right].
\end{aligned}}
\tag{12}
\]

The first line bounds all six actual and reference values and all
twelve corresponding first derivatives. The second bounds every
actual-minus-reference value and derivative. The original numerator
$P/Z^2=s_2\tau_1-s_1\tau_2$ is unchanged. Its determinant and root
margins are the separate tests (5)–(7) of the sibling theorem.

### A fully explicit canonical budget for the bare reference currents

This paragraph computes only a reference source budget; it does not
identify the transported physical source dictionary with that reference.
Let $V_s$ be the number of spatial sites on one terminal time slice.
The original clover is

\[
 F_{\mu\nu}(x)=\frac18\sum_{\text{four clover paths}}
                   (U_p-U_p^{-1}).
\]

Each compact $SU(2)$ summand has operator norm at most two, so
$\|F_{\mu\nu}\|\le1$. In the original basis
$T_a=-i\sigma_a/2$, its full color vector has Euclidean norm at
most two. The complete gamma matrices are unitary. The original six
clover planes therefore give row norm at most twelve for $\chi$
and $S_0$; the three planes in $T_0$ give at most six.

For a fixed output spinor index, the corresponding canonical row
sums are bounded by

| Original insertion | Euclidean row norm | Canonical absolute row sum |
|---|---:|---:|
| $\chi(0)$ | $12$ | $12\sqrt{12}$ |
| $\chi_t$ | $12\sqrt{V_s}$ | $12\sqrt{12}V_s$ |
| $(\partial_0^cS_0)_t$ | $12\sqrt{V_s/2}$ | $12\sqrt{12}V_s$ |
| $(\partial_0^cT_0)_t$ | $6\sqrt{V_s/2}$ | $6\sqrt{12}V_s$ |

The two derivative slices are distinct and have coefficient magnitude
one half, which gives the displayed Euclidean square sum. The
canonical bounds follow from Cauchy–Schwarz on the twelve original
spinor-color entries at each site and the full spatial sum.

Thus the complete exponential of these sixteen source couplings,
including every degree, obeys the canonical bound

\[
 \|Q_0\|,\ \|Q_0^{-1}\|
 \le \exp\!\left[8\rho\sqrt{12}(30V_s+12)\right]
 \tag{13}
\]

when these are precisely its source factors. For additional prescribed
tags and contact/composite factors, multiply by their actual complete
norm bounds. Every original linear tag with row $F_j$ costs at most
$\exp(2\rho_j\sup_U\|F_j\|_1)$ canonically; a complete even contact
or composite exponent costs the exponential of its full norm.
The inverse exponential has the same bound. Equation (13) alone is
not a bound on an unspecified larger source family. The calculation
uses the original canonical currents; physical rescaling factors,
if part of the transported dictionary, remain in that dictionary.

## 5. Full interaction dependence and rooted norms

For two complete factors $R_j,\widetilde R_j$ satisfying the same
bound (5), subtraction of their normalized functionals gives

\[
 \left\|
 \frac{\langle R_jQ_0\rangle_m}{\langle R_j(0)\rangle_m}
 -\frac{\langle\widetilde R_jQ_0\rangle_m}
       {\langle\widetilde R_j(0)\rangle_m}
 \right\|_\rho
 \le
 \frac{A_{\rm terminal}(1+A_{\rm terminal})B_{\rm source}}
      {(1-A_{\rm terminal}r)^2}
 \|R_j-\widetilde R_j\|.
 \tag{14}
\]

Indeed, the first numerator difference costs
$A_{\rm terminal}B_{\rm source}\|R_j-\widetilde R_j\|$.
The second denominator costs $A_{\rm terminal}\|R_j-\widetilde R_j\|$
and the other numerator costs $A_{\rm terminal}B_{\rm source}(1+r)$.
The combined coefficient is exactly $1+A_{\rm terminal}$, because
$(1-A_{\rm terminal}r)+A_{\rm terminal}(1+r)=1+A_{\rm terminal}$.

If the full even interaction is $u_m(U,\lambda;\eta)$ and
$R_j=e^{u_m}$, then the complete Banach-algebra exponential gives

\[
 r=e^v-1,\qquad
 w=e^v\sup_{m\in J}\|\partial_m u_m\|,
 \qquad \sup_{m\in J}\|u_m\|\le v.
 \tag{15}
\]

Every source-dependent term is included in $u_m$. The derivative
in (15) is its complete derivative in the original mass coordinate.
For two such interactions, the integral of the exact exponential
derivative bounds their density difference by $e^v\|u_m-\widetilde u_m\|$.
Equations (11) and (14) therefore supply the sibling theorem's value
Lipschitz constant

\[
 \boxed{
 K_{\rm amp}
 =\frac{A_{\rm terminal}(1+A_{\rm terminal})B_{\rm source}e^v}
 {\rho^2[1-A_{\rm terminal}(e^v-1)]^2}.}
 \tag{16}
\]

For a directly controlled polynomial coordinate $R_j$, omit $e^v$
in (16) and use the $r$ of (5). Thus no full compact logarithm
is required. A sufficient explicit normalizer test in the exponential
case is $v\le\log(1+1/(2A_{\rm terminal}))$.

For the existing rooted C10 norm, a complete additive support
representation obeys, in that same decomposition norm,

\[
 \|u_m\|\le \|u_m(\varnothing)\|
                    +V\|u_m\|_{\rm rooted},\qquad
 \|\partial_m u_m\|
 \le\|\partial_m u_m(\varnothing)\|
                    +V\|\partial_m u_m\|_{\rm rooted}.
 \tag{17}
\]

Every nonempty support is counted at least once in the sum over all
terminal roots; the original exponential support weights are at
least one. The empty-support term is the entire source polynomial
carried there, including scalar and source-only contact terms. Only
an exactly common source-independent vacuum scalar has the cancellation
specified after (4). No source-only contact can be discarded as vacuum.
The same proof gives (17) for a rooted canonical companion, if that
stronger rooted norm is actually the available input. The invariant
rooted norm is not being declared to dominate the canonical norm:
equation (3) is separately valid in each of them.

The constant in (16) uses the chosen **global** complete norm. If the
backward graph uses a rooted interaction coordinate, apply (17) also
to differences:

\[
 \|u_m-\widetilde u_m\|
 \le\|u_m(\varnothing)-\widetilde u_m(\varnothing)\|
       +V\|u_m-\widetilde u_m\|_{\rm rooted}.
 \tag{17a}
\]

Thus its nonempty-support Lipschitz coefficient is
\(VK_{\rm amp}\), and its empty-support coefficient is
\(K_{\rm amp}\), with the two contributions retained in the graph's
actual product norm. If that product norm is the sum of these two
unweighted coordinate norms, \(VK_{\rm amp}\) bounds the total for
\(V\ge1\). A global-norm Lipschitz constant must not be inserted
unchanged into a differently normalized rooted graph norm.

## 6. Exact conversion from the actual C10 reference

The actual C10 reference is $\pi_j(U)dU\,d\gamma_0(\lambda)$, where

\[
 d\gamma_0=2^{-6V}d_C\lambda\,e^{-\lambda^TC\lambda}.
\]

Keep its normalized positive gauge marginal $\pi_j$. Assume it and
the fixed coupling are independent of the mass varied in $J$, as
in the original prescription. Suppose $Q_0$ is the complete source
exponential just described, or has a controlled inverse at the same
source radii. The reference Wilson density relative to C10 is exactly

\[
 \rho_{\rm Wilson}
 =2^{6V}\pi_j^{-1}e^{-S_W/g^2}
   e^{-\lambda^TC(D_W(m)-2)\lambda/2}Q_0.
 \tag{18}
\]

If $\rho_j$ is the actual complete C10 density, including its source
dictionary, the exact relative factor in (4) is

\[
 \boxed{
 R_j=2^{-6V}\pi_j e^{S_W/g^2}
      e^{\lambda^TC(D_W(m)-2)\lambda/2}
      \rho_jQ_0^{-1}.}
 \tag{19}
\]

Any common vacuum scalar must first be removed by its recorded exact
value from both the density identity and its derivative. The equality
in (19) divides by no physical partition or background Pfaffian.

Here is a fully explicit conversion in the stronger canonical metric.
The full Wilson operator gives $\|D_W(m)-2\|\le m+6$ for $m>-1$.
For a $12V$-dimensional matrix, entrywise Cauchy–Schwarz gives

\[
 \sum_{p,q}|[C(D_W-2)]_{pq}|
 \le(12V)^{3/2}\|C(D_W-2)\|
 \le(12V)^{3/2}(m+6).
\]

The complete quadratic exponent consequently has canonical norm at
most $2(12V)^{3/2}(m+6)$, because $h=2$ and its skew entries occur
once per pair. Its full mass derivative has canonical norm at most
$2(12V)^{3/2}$. These bounds use entries in the original canonical
basis; no unitary invariance of that metric is assumed.

Also $0\le S_W\le48V$. The last normalized kernel's density ratio
bound and integral one give both

\[
 e^{-32V/g_{\rm last}^{2}}\le\pi_j(U)
                  \le e^{32V/g_{\rm last}^{2}},
\]

as in [the terminal source interface, equation (9)](../../stage45_20261124/sources/complete_terminal_source_interface.md).
Using $\|Q_0^{-1}\|\le B_{\rm source}$, the following two completely
specified choices suffice in (5):

\[
\boxed{\begin{aligned}
 \sup_{m\in J}\|R_j-1\|\;&\le\;
 2^{-6V}B_{\rm source}
 \exp\!\left[
 \frac{32V}{g_{\rm last}^{2}}+\frac{48V}{g^2}
       +2(12V)^{3/2}(m_++6)\right]
 \sup_{m\in J}\|\rho_j-\rho_{\rm Wilson}\|,\\
 \sup_{m\in J}\|\partial_mR_j\|\;&\le\;
 2^{-6V}B_{\rm source}
 \exp\!\left[
 \frac{32V}{g_{\rm last}^{2}}+\frac{48V}{g^2}
       +2(12V)^{3/2}(m_++6)\right]\\
 &\qquad\times
 \sup_{m\in J}\left[
 \|\partial_m(\rho_j-\rho_{\rm Wilson})\|
       +2(12V)^{3/2}\|\rho_j-\rho_{\rm Wilson}\|\right].
\end{aligned}}
\tag{20}
\]

In (20), choose the right sides as $r,w$, or use any larger bounds.
The displayed left sides are the actual complete errors. If the norm of $Q_0^{-1}$ has a different known bound, use
that bound in place of $B_{\rm source}$ in (20). The derivative of
$\rho_{\rm Wilson}$, including its complete mass quadratic, is part
of the displayed density difference. The second term in the line
for $w$ is the derivative of the inverse reference multiplier in
(19); it cannot be omitted.

The same explicit bounds are valid using the frozen decomposition
norm, since its quadratic and source inverse norms are no larger
than these displayed canonical upper bounds. More sharply, its
unitary two-form estimate replaces $2(12V)^{3/2}(m_++6)$ by
$24V(m_++6)$, and replaces $2(12V)^{3/2}$ by $24V$. These
sharper factors apply only to the decomposition metric. In either
case (18)–(20) specify the complete comparison of references, rather
than inferring it from a remainder small relative to a different
quadratic operator.

## 7. Scope and verification

Equations (3), (7)–(9), (12), (14), (16) and (20) retain every source
coefficient, contact, scalar contribution and higher fermion degree.
They bound arbitrary joint compact gauge coefficients. They are
finite-terminal inequalities with all volume, coupling, source-radius
and reference-conversion costs displayed. No background inverse,
free Gaussian substitution for the interacting measure, or deletion
of a singular source coefficient occurs.

A finite terminal geometry does not itself make the norms in (5),
(15), (17) or (20) uniform in ultraviolet depth. The complete original
fine-source descendants can carry depth-dependent norms, and the
actual generated interaction need not be small. The missing B08 input
is still a proved actual full physical output satisfying these norm
tests, the sibling theorem's reference determinant/endpoint/slope
margins, and its repeated-map hypotheses on the unchanged simultaneous
coupling/mass prescription.

### Executed complete finite algebra

The companion [exact verifier](verify_canonical_ward_comparison.py)
was executed with

```sh
python3 -I -B n1/research/stage41_ward_20261124/sources/verify_canonical_ward_comparison.py
```

It retains twelve Majorana generators and sixteen external generators:
three full disjoint spinor rows and a fourth full spinor with coincident
canonical rows. Two quadratic source contacts and a complete fourth-degree
contact are retained in the reference source exponential. The perturbation
contains its mass-dependent scalar, quadratic, quartic, sixth-degree
and fully saturated twelfth-degree fermion terms, mixed fermion/source
terms, source-only contacts, and fully saturated sixteenth-degree source
coefficient. All \(65\,536\) external labels, including every zero
coefficient, are traversed for each complete source family.

The [certificate](canonical_ward_comparison_certificate.json) records
exact rational checks at \(m=-1/2592,0,1/2592\):

| Executed check | Exact count |
|---|---:|
| External labels across nine complete normalized source families | \(589\,824\) |
| Gaussian coefficients compared with independent recursive Pfaffians | \(12\,288\) |
| Gaussian mass derivatives compared with independently differentiated Pfaffians | \(12\,288\) |
| Canonical insertion value and derivative bounds, including all degrees | \(24\,576\) |
| Complete quotient-difference and mass-derivative identities | \(786\,432\) |
| Common vacuum scalar value and derivative cancellation identities | \(786\,432\) |
| Whole-polynomial denominator, cap, error and Lipschitz bounds | \(45\) |
| Six-amplitude cap, derivative, error and Lipschitz bounds | \(234\) |
| Full fermion/source saturation controls | \(12\) |
| Complete source/quadratic/scalar inverse-reference controls | \(10\) |
| Source-only dictionary counterexamples | \(3\) |

In the last controls, the source-free density and partition are
identical, while a source contact changes the first scalar contraction
by \((1+m)/2^{20}\) and its complete mass derivative by \(1/2^{20}\).
Thus even this exact finite example forbids inferring source matching
from action matching alone.

The verifier contains no floating-point arithmetic. Its auxiliary
quadratic form is not asserted to be a Wilson operator on a compact
gauge ensemble. Its functional bounds are checked only at the three
listed masses; no interpolation or ultraviolet conclusion is drawn
from those finite samples. The analytic argument above proves the
general original-source comparison. The finite replay separately
checks the all-coordinate polynomial, derivative and normalization
identities it actually executes.

**Signed:** ChatGPT, GPT-6 Astra Pro, `sources` agent, under Li Botao.
