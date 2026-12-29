# A finite trace term forced by the four neutral bilinears

Use the input, spin frame, limits and assumptions of [Mass](mass.md).
Use the plus output first. Keep the current $J_N$ in the units of
[Matrix (1)](../overlap_original_current_matrix_dec27.md).
A superscript $\flat$ denotes the gamma trace projection on a vector
spinor, $\sharp$ its complementary projection. Both act on the
**external** indices of the local contact.

## 1. The unmodified derivative

For the neutral bilinear $\mathsf A_\mu=X^TC\gamma_\mu\gamma_5X/2$ of
[Witness (1)](../overlap_running_witness_dec25.md) use the sum
$a_N\mathsf A_\mu[g]$ over fine sites on the scalar profile $g$.
The brackets on $\mathsf A_\mu$ denote the unweighted site sum,
as for $\mathsf M_\pm$ in [Contact (2)](../overlap_regulator_contact_dec27.md).
There is **no** $1/\beta_N$ here. At fixed spin letters the link
derivative is zero. The skew matrix $C\gamma_\mu\gamma_5$ gives
$$
\begin{aligned}
 L(a_N\mathsf A_\mu[g])
   &=-2Z_N[\gamma(F)\gamma_\mu\gamma_5 X](fg)\\
   &=+2Z_N S_\mu[fg]\\
   &=\frac{2k_1}{\hat u_1-\hat u_2/2}\,J^\sharp_{\mu,N}(fg).
\end{aligned}                                                        \tag{1}
$$
Indeed the output projector selects $X_-$ after the one gamma
matrix changes chirality. Here $S_\mu=\gamma(F)\cdot\gamma_\mu X$
and the square brackets on the odd field have the current units
$a_N/(h_Nt_N)$. The coefficient tends to $2$. With minus output
the eigenvalue of $\gamma_5$ on the selected letter is $+1$, giving
the opposite overall sign.

The input has a nonzero limiting vector. In the older fixed-ratio
integration, with reference length $a_0^1$, slot weight $h^1$ and
depth $N_1$ of [Matching (1)](../overlap_current_comparison_matching_dec26.md),
its vector in field coordinates is
$$
 \frac{(h^1)^2}{(a_0^1)^3}
      \left(\prod_{\substack{0\le j<N_1\\\mathrm{steps}}}
                           \lambda_j^{\rm a}\right)v_\mu .           \tag{2}
$$
The vector $v_\mu$ is the axial basis of Witness (16) in the same
order. This follows by inverting $a_N^4 C^1$ on the coefficient
$a_N$ and using Witness, Lemma 1. Use the common pair sign if writing
$v_\mu$ in operator order. By Witness (3) the logarithm of a tail
starting at $j$ is bounded by $\varepsilon_j\to0$ uniformly in
the end of the tail. Finite products converge by Witness §6.
Use the invertible $U_{d,N}$ of Matching (2) for the new schedule.
The singleton number is zero by Matching §1. These four limits
span the neutral space.

## 2. Identifying the traceless part of the current contact

The traceless part of the limiting positive-derivative contact on
(2) is $-2J^\sharp$. We give the comparison since the relative
errors for the trace cannot be estimated by the same argument.

Take the plateau and separated tests $W$ of Contact §1, retaining
all four components $\mu$ until projection. The charge of the
axial insertion is zero. The part of $W$ to keep now has charge
$+1$ modulo four, since the current is of charge $-1$.
On this part one may use the full equations as in Contact §4.
With its output spinor index open, project the ordered pair of
the current and the axial vector by $\sharp$. The only allowed
positive weight is $7/2$ and the profile jet is constant. At
this weight and charge the three parts in
[Algebra §2 after (9)](../overlap_supercharge_algebra_dec25.md)
are irreducible and inequivalent already for the double cover of
the proper signed permutations. Only $(1,1/2)$ occurs in the
traceless vector spinor. Its stencil is $S_\mu$. This rules out
a coefficient of $T'_\mu$ before any conversion of the raw
units. The conclusion applies to each covariant pair subtraction
and to the regenerated one-label readings, with the averaged
placements used in Contact.

For detail, the replacement of the second vertex in Contact by
$\mathsf A_\mu$ changes its proof as follows.

* In (5) there the second vertex still has two slots without
  derivative at one site, with a fixed spin matrix and no link.
  Its bound is $CP M_{s,N}^{1+1/100}$, where $M_{s,N}=a_s/a_N$.
  The first vertex for each breaking remainder has bound
  $CP M_{s,N}^{-3/2+1/100}$. Their product on the first join
  gives the exponent $-1/2+2/100$. The projected zero-reading
  map has exponent at most $-1/2+1/100$ eventually. Thus Contact
  (6) gives the same $CP^A M_{s,N}^{-1/3}$ bound for some fixed
  power $A$, with $P,K$ the factors of Contact (4). This step
  uses all twenty-four components before the last projection.
  It also gives the same tail $CP^A2^{-K/4}$ for the inverse
  transport of the reading in bare units.
* In the last $K$ steps at a connected join one spin end of the
  first vertex must contract with one of the two axial ends in
  the flat model. A self-contraction of the axial pair leaves a
  number times a disjoint first vertex and cancels in the connected
  difference. The flat lifted contraction to the two choices of
  axial end has the additional fixed matrices $C\gamma_\mu\gamma_5$
  and their permutations. The position sum of the first vertex at
  fixed spin end on a constant curl still vanishes term by term
  in the three cases of Contact §3. No equality between the two
  incoming chiralities is used. The centered and projected
  kernels, placement changes and moment costs of Contact (7)
  therefore give the same upper bound $P^{A(K+1)}x_N^{-1/2}$
  for the remaining reading, where $x_N$ is the comparison
  inverse coupling. The only new operations have bounded
  finite-dimensional norms. Both bounds tend to zero by
  Contact (4).
* For the gluino row the analog of Contact (8) replaces
  $P_\pm X(y)$ after $1-D$ by $\gamma_\mu\gamma_5 X(y)$.
  The identity gives (1). In the $D$ part the free symbol at
  constant spin is still $D(0)=0$. The derivative supplying
  the one curl must hit the clover. The one-vertex estimate
  of Contact §4 therefore gives a vanishing coefficient in
  the same bare units. For the gauge row the explicit link
  derivative of $\mathsf A_\mu$ is zero. All remaining one-
  and two-slot terms retain the factor $g_0^2/2$ and the
  bound $P^A g_0^2/t_N$ of Contact §4. The charge restriction
  applies after the complete contractions, with both deletion
  orders kept. Deletions at $W$ have the same separated
  exponential estimate.

For the regenerated terms the covariance used above is that
of the entire translated, placement-averaged array. Namely, a
proper signed permutation sends a history and its chosen anchor
to another history and anchor of the same weight. The spin
rotations act on the two incoming matrices and on the outgoing
stencil. The readings, columns and their inverse on a whole
weight are intertwiners by
[Columns §§1–2](../overlap_schedule_columns_dec26.md).
This property is preserved by the subtraction of a product
of means and by the recursion of
[Products (4)](../overlap_schedule_products_dec26.md).
It is used on the complete reading and need not hold for a
single tree, a single external detector or a box boundary.

At fixed observation level $s$ the residual one-label bound
above is multiplied by
$$
           a_N Z_N\le C_\epsilon a_N^{1/2-\epsilon}
$$
by [Breaking (12)](../overlap_schedule_breaking_dec26.md).
Take $0<\epsilon<1/2$. Since $\log P/\log(1/a_N)\to0$,
this kills every such term. For each of the six completed
pair remainders apply
[Parts (5)](../overlap_schedule_regulator_parts_dec27.md)
with (2), by expansion in a fixed basis. This gives
$C_{d,f,g,W}a_N^{1/20}$. For the subtracted local terms
after projection one has a coefficient tending to zero
times $Z_NS[fg]$, which is bounded against the detectors
by Matrix (1)–(2). The same bound applies to the projected
errors of both equations. In particular we have not multiplied
a vanishing error by the potentially growing $Z_NT'[fg]$.

By Contact (1) and Parts (1), on the central difference
$\partial^c$ the exact identity is
$$
 J_N(\partial^c f)=-Z_N\mathcal E_1^{(-)}(f)
              +q_NZ_N\mathcal E_2^{(-)}(f)
              +Z_N\sum_{\substack{i=1,\ldots,6\\
                                \mathrm{breaking\ parts}}}
                          \Delta_N^i(f).                           \tag{3}
$$
On the plateau the difference from the ordinary derivative
is supported away from both the axial insertion and $W$
for sufficiently large $N$. Its smooth seminorms tend to
zero by the central difference bound in
[Pair §5](../overlap_schedule_pair_contact_dec27.md).
The separated product with the actual current is bounded
in these seminorms. Hence (1), (3) and the detector
injectivity of [Mass §2](mass.md) give
$$
 \left[\mathsf q\!\left(\lim_d\lim_N a_N\mathsf A_\mu\right)
          \right]^\sharp=-2J^\sharp_\mu,\qquad
 \left[\bar{\mathsf q}\!\left(\lim_d\lim_N a_N\mathsf A_\mu\right)
          \right]^\sharp=2\bar J^\sharp_\mu .                     \tag{4}
$$
Here $\mathsf q,\bar{\mathsf q}$ enclose the field by the
positive profile derivatives of the two currents. The last
formula uses the opposite charge in the same argument.
All components are compared in field order.

## 3. Determining the missing contact

Let $R$ be the transported neutral vector of Pair §1. In the
undotted and dotted spin frames of
[Algebra (17)](../overlap_supercharge_algebra_dec25.md)
the antisymmetric spin components of the currents are exactly
their $\flat$ parts. Consequently the two formulas there give
$$
 \mathsf qR=J-\tfrac43 J^\flat
            =J^\sharp-\tfrac13J^\flat,\qquad
 \bar{\mathsf q}R=-\bar J+\tfrac43\bar J^\flat
            =-\bar J^\sharp+\tfrac13\bar J^\flat .                 \tag{5}
$$
Indeed on the undotted side the trace component in Algebra
is $r\epsilon_{\alpha\beta}\bar\Lambda_{\dot\beta}$, with
$r$ its anomaly coefficient, $\epsilon_{\alpha\beta}$ the
alternating spin tensor and $\bar\Lambda$ the odd descendant.
The correction is $-4/3$ times precisely that component.
The dotted side has the opposite sign.
The transport of the singleton flux follows by placing the
current on a separated shell, as in Pair §3, item 4.
The transported older current is $\kappa J$ by Pair,
Theorem 4, with $\kappa\ne0$ in its channel. The same
factor multiplies the enclosing operation, so it cancels
from (5). There is no second rescaling of $R$.

The four neutral inputs form one vector representation,
with neither a number nor a null vector. By (2) the
limit is a common scalar multiple of $R_\mu$. The sharp
part of (5) is nonzero by Parts, Theorem 3. Comparing with
(4) therefore gives, in the transported field algebra,
$$
       \lim_d\lim_N a_N\mathsf A_\mu=-2R_\mu.                      \tag{6}
$$
Thus in the prescription **retaining zero gauge action
on a link-independent bilinear** the two gluino outputs
are fixed. They are the negatives of the corresponding
positive-derivative contacts. Their relation to the literal
shifts is
$$
\begin{array}{c|c|c|c}
 \text{output}&\text{limit of (1)}&\text{local correction}
                           &\text{completed gluino action}\\ \hline
 +&  2J^\sharp& -\tfrac23J^\flat
                      & 2J^\sharp-\tfrac23J^\flat\\
 -& -2\bar J^\sharp& \tfrac23\bar J^\flat
                      &-2\bar J^\sharp+\tfrac23\bar J^\flat
\end{array}                                                        \tag{7}
$$
In particular the correction cannot vanish by Parts,
Theorem 3(a). Its sign is determined by the profile
derivative in (3). The calculation does not identify an
individual summand of the unprojected breaking with that
correction.

## 4. Realization on every list

For the plus output use the finite field
$$
 2 Z_NS_\mu[fg]-\tfrac23 J^\flat_{\mu,N}(fg)
   =2 Z_NS_\mu[fg]
       -\frac{2\hat u_2}{3a_N\Lambda_N}T'_\mu[fg].                 \tag{8}
$$
Use the opposite overall sign and the reflected current
coefficients on the other output. This is an explicit
microscopic mixing. Relative to $2 Z_N$ the added coefficient
in (8) is $-\hat u_2/(3k_1)$, tending to zero. Its product
with $\beta_N$ has limiting modulus $1/(2\pi^2)$ under the
extra hypotheses of [Trace (1)](../overlap_regulator_trace_dec27.md).
In physical units its contribution is finite and nonzero.

The difference between (8) and $-k_N^{V_J}$ on the input
in (2) tends to zero as a field vector by (4)–(7),
Matrix (2) and the absence of lower fields, jets, numbers
and nulls at this weight. This comparison uses the successive
limits. No use of (5) at fixed period is needed.
For an identically zero gauge block at finite cutoff take
the gluino block to be $-k_N^{V_J}$ itself. Equivalently add
the just specified vanishing difference to (8), with sign
chosen to obtain $-k_N^{V_J}$. Do this also on the two
charged columns using Mass (3). In (4) of Mass substitute
these finite targets for the literal derivatives.

On all six columns the changes and their inverses of input
basis are bounded on the selected tail. Add the whole
signed insertions of the changes to both sides of
[Conditional (3)](../../overlap_e12_physical_draw_actions_20261229/conditional.md)
on the physical and equation factors, leaving the elementary
observations unchanged. In [Marks (4)](../../overlap_e12_physical_draw_actions_20261229/marks.md)
the new terms not meeting the marked set subtract out.
For a term that meets the set the cutoff is identically one
near the incident diagonal, including for all test jets.
This proves the claimed implantation of the changes.
The six breaking changes and both ordered identities are
exactly those of Mass §4. Every insertion uses the entire
complementary product on the same draw. The finite-basis
argument of Mass §3 gives the limit with arbitrary admitted
spectators. Every larger incident set made solely of these
six fields still has top at most $5/2$ and odd parity.
For lists with higher fields only the indicated singleton
incidences have been identified here.
