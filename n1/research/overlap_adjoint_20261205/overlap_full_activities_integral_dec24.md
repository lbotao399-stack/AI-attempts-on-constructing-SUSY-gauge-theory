# A rooted majorant before summing the new labels

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Use [join §§1–3](overlap_full_activities_join_dec24.md)
and [weights §§1–3](overlap_full_activities_weights_dec24.md)
through **fde649570412588dc603b525f555657b1546bb18**.
Take the integer $k\ge4$ of [domain §1](overlap_full_activities_domain_dec24.md)
fixed.

## 1. Finite constants

We specify bounds by a common integer $P_*$ so the choices
of the radii can be checked independently of their numerical
efficiency. In this note $R$ is the new threshold for the
hard coordinates and the outgoing faces. Use $R_{\rm in}$
for an inherited incoming face threshold. Use the convention
that there is no such threshold on the first input.
Put
$$
             \zeta=\min(d'\delta/(2M_0),d'/4,1/4)
$$
from [rough (1)–(2)](overlap_full_activities_rough_dec24.md).
Choose $P_*\ge 10^6(k+1)!$ to dominate the following finite
numbers, increasing it also to dominate any of their displayed
products used as single bounds below. No threshold, field
radius, inverse source radius or inverse gauge mark radius
is used in this choice.

* Include $B,A,\epsilon^{-1},\zeta^{-1},L_1$ from rough
  §1, $B+B^3/\epsilon$, $B(1+A)^3+2/\epsilon$, all the
  bounds $C_0,C_1,C_2,D_0,1/s_0$ of weights, and
  $300D_0 C_0$. Use the enlarged $D_0$ of join §3 for
  projecting supports and roots. Include the sum through
  $k+1$ of the unscaled derivative bounds of every fixed
  local cutoff profile, Haar ratio and bare $q$.
* Include the numbers of ordered incidences at a site,
  lengths, support sizes and derivative bounds through
  $k+3$ of the finite words and coefficient matrices of
  reserve and center, apart from the factors $R,\sqrt\beta$
  and their powers. Bounds for a list of scalar or fermion
  network terms use **sums of norms**, without counting
  all network words. Group the short terms meeting a seed
  inside its integration and use (7) of weights.
* For one prescribed outgoing flag, one large hard
  three-vector or one omitted incoming positive term,
  include the size of the neighborhood containing all
  associated mandatory finite factors and their supports.
  Include the number of hard three-vectors and of finite
  gauge pieces and linear terms there, the number of
  outgoing terms omitted per flag, and the logarithm
  of the product of the fixed sup bounds there (replace
  bounds below one by one). Include the number of
  possible such seeds seeing a given root. Use the finite
  support size cutoff $T$ of weights for the short terms.
  Only $|D|$ incoming positive-term deletions are seeds
  of this kind. A skipped incoming $q$ alone leaves the
  factor one without forcing any integration.
* Include the constant bounding
  $\sqrt\beta |1-U_p|/R$ on an all-small support with
  unflagged local face arguments, using the absolute row sums
  of $T_J,T_J^2L$ in center (1), four link factors and
  $3R$ for each scaled coarse chord. Require
  $R_{\rm in}\ge2P_*R$ on an inherited input.
  Then on every optional incoming face support that
  factor is one in a neighborhood. The initial
  $w(U_p)/w(1)$ instead differs from one by at most its
  derivative bound times $P_*R/\sqrt\beta$.

One can use upper bounds throughout. For the polynomial
errors of [reserve (7)](overlap_full_activities_reserve_dec24.md)
take $\eta$ to include the absolute rooted sums through
$k$ unscaled derivatives of $K_J$ and $K_J L$, with
the latter multiplied by three, and the unmarked bounds
of rough. Keep each entry on its finite support. Use
$$
     M_0\eta\le\epsilon,\qquad
 P_*^2\big(R^3/\sqrt\beta+\eta^2R^2\big)\le1,\qquad
       3R/\sqrt\beta<\theta/2                                      \tag{1}
$$
with $\theta$ from lift §4. Use also the Taylor neighborhoods
in rough and the hard Haar support conditions there.

## 2. Mandatory integration

Write $m_H,m_L,m_D$ for the counts of outgoing flags,
large three-vectors and incoming deleted positive terms
in a component, $m_B=m_H+m_L+m_D$. Let $\Delta'$ be
the price per omitted positive term required in the
outgoing norm. The undifferentiated mandatory part, after
pricing the new omissions and taking the integrals, costs
at most
$$
 \boxed{\displaystyle
  \exp\left[
    -\frac{R^2}{4P_*}(m_H+m_L)
    +P_* R^2 m_D+
        P_*^3(1+(r')^2)m_B+P_*\Delta' m_H
       \right] .}                                                   \tag{2}
$$
When other factors are selected in the component, multiply
by their own sup majorants. This estimate is in coefficient
absolute sums.

Indeed take the variables of the mandatory gauge factors
together. If further large coordinates or flag-neighborhood
variables are needed, include their standard Gaussians too.
There are at most $P_* m_B$ three-vectors by the incidence
choices (enlarge the bound for the union per seed).
All remaining coordinates integrate against normalized
good measures. [Rough (2)](overlap_full_activities_rough_dec24.md)
bounds the Gaussian exponent together with every selected
gauge exponential by
$$
    -\zeta(\|\phi\|^2+Z^2)+P_*R^2m_D+m_B .
$$
Here the norm is on that union and $Z^2$ includes the scaled
squared chords at all faces of $H$. Use (1) for the last
error term. Haar supports for selected logarithms are
enforced as in rough §1. The ratios at hard Haar variables
and the first collar are bounded on the union. Inherited
face factors and outgoing partition factors are at most
one. The mandatory scalar and quadratic differences cost
(7) of weights. Reserve $\zeta/4$ on the squares for the
two threshold prices and $\zeta/4$ for positive derivatives.
Integrate the remaining Gaussian with mass $\zeta/2$,
using at most $2\zeta^{-3/2}$ per three-vector from
the standard normalization and $p^{-1}\le2$.
All of these costs, including (7) of weights, fit the third
term of (2). The $m_H$ flagged choices cause at most
$P_*m_H$ omissions. A whole neighborhood meeting several
seeds is charged once or overestimated by the sum of their
bounds. In particular a large incoming support with no
deletions and no other seed has **no** such mass loss.

## 3. Optional majorants

Use $s_{\rm test}$ in the outgoing root sum with
$s_{\rm test} D_0\le s_0/4$ and $s_{\rm test}P_*\le1/4$.
For the incoming gas require also
$s_{\rm test}D_0\le s_{\rm in}$, its given support exponent.
Use the following nonnegative weights on the primitive labels
of join §2. Except for the support factors, their product
bounds a component integral in (2).

* Use the original incoming coefficient norm with the
  incoming powers of the radii as in join §1, including
  the actual derivative norm at $\rho_0/\sqrt\beta$.
  Give it the price
  $\exp[(P_*R^2+P_*^3(1+(r')^2))\,|D(X)|]$ from (2).
  Use (1) of join for the mean and contraction choices
  with their entry bounds through $k$ derivatives
  before substitution. In these derivative bounds
  rotations on the two ends can be included at the
  cost of a fixed enlargement of $C_0$.
* Use the remaining per-seed factors of (2) for outgoing
  flags and large coordinates.
* For optional finite terms use the sums of their
  exponential deviations, with all ordered derivatives
  through $k$ at radius $1/\sqrt\beta$. Away from flags
  and large coordinates, (4) of center for a positive
  piece has exponent
  $-\mathcal R_\gamma+Q_\gamma(y+u,f)$.
  By the local expansion (4) of reserve this has
  bound $C(1+R)^{k+3}/\sqrt\beta$ also with the scaled
  derivatives. In detail write the smooth product in
  the independent near-identity variables $v$ and
  $\operatorname{Im}V_P$, keeping rotations as separate
  smooth arguments. The Taylor remainder contains
  three small factors. Every one and each of its
  scaled derivatives is bounded by $C(1+R)/\sqrt\beta$,
  using (1) of center. Derivatives on other factors
  keep bounded smooth coefficients. Multiply by $\beta$.
  The face remainder is quartic with the same bound
  enlarged by one power of $1+R$. The hard Haar deviations
  use one small factor. The ordered residual pairs
  and linear terms together cost at most
  $C(1+R)^2\eta$ in the scaled sum by their entry
  bounds. For the other differences use (6) of weights.
  At a bound at most one per exponent, a convenient
  combined rooted bound for the optional short deviations
  is
  $$
     P_*^{20(k+3)^2}(1+r')^2(1+R)^{(k+3)^2}
                                 (\beta^{-1/2}+\eta).               \tag{3}
  $$
  Indeed there are at most $P_*$ gauge terms per root,
  their support weights are at most $e$, and each of
  at most $k+3$ differentiated factors uses the
  neighborhood and derivative bounds above. Taylor
  expansion through order three and the chain rules
  through $k+3$ cost fewer than $[P_*^{10(k+3)}]^{k+3}$
  by the ordered product rule, using $P_*\ge10^6(k+1)!$.
  The grouped network sum uses (6), independently of
  the number of individual words.
* For longer terms use their original log majorants
  through $k+1$ derivatives multiplied by $e$ for the
  deviation, under the smallness test in weights §3.
  With the support exponent included their rooted
  sum is at most
  $$
               e P_*(1+r')^2 e^{-s_0 T/2}.                          \tag{4}
  $$
  Positive derivatives after substitution use the
  additional polynomial below.

## 4. Derivatives of a joined integral

The same majorants suffice at a smaller positive derivative
radius, with a single factor of two and a small reduction
in the support exponent. We give the dependence to avoid
an order-dependent radius per Grassmann coefficient.
Let $n\ge1$ be the sum of the enlarged support sizes of
the selected primitives before joining. Set
$$
 L_* = 10^4(k+3)^6,\qquad
 B_*=\big[\,2P_*(1+R+R_{\rm in}+r'+\rho_0^{-1})\,\big]^{L_*},       \tag{5}
$$
using $R_{\rm in}=0,\rho_0=1$ on the first input when
only the undifferentiated singleton tags enter. At
gauge radius $1/\sqrt\beta$, the positive derivative
part of the integrated coefficient norm is bounded by
$B_*(1+n)^{L_*}$ times the product majorant above.

Here are details of the estimate. On the mandatory union
write $t_\phi=\max |\phi_e|$, with the maximum taken
as zero for an empty union. Outside it all coordinates
are bounded by $R$. On every contributing tuple all
coarse chords needed by the scaled gauge actions are
bounded by $(3R+Z)/\sqrt\beta$. Scaled positive derivatives
of $v$, its magnitude and the magnitudes of the local
incoming face chords are at most
$$
       P_*^{4(k+3)}(1+R+Z+t_\phi)/\sqrt\beta
$$
by (1) of center, the finite derivative bounds and the
unitary product rule. For a chord use the matrix difference
before taking norms. Every term in the differentiated
$\beta R_\gamma$ has two such factors counting the link
differences, or the two hard coordinates in (2) of reserve.
When both derivatives fall on a single factor the second
factor still occurs. Derivatives on smooth matrix
coefficients give at most $k$ additional factors of the
same displayed type, bounded without using the denominator.
The same argument applies to center (2), the hard deletion
and the residual linear and quadratic forms. It applies
also at a large face, where the $Z$ term is necessary.
For the inherited face cutoff the argument is a scaled
squared chord divided by $R_{\rm in}^2$. Its derivatives
occur only on the transition region. The first collar
and Haar ratios use smooth compact bounds without
dividing by their values. The unmarked exponential bound
of rough (2) remains available after positive derivatives
since differentiated exponentials retain their exponential.
In using Haar support for a differentiated ratio all
derivatives vanish outside that same support.

At most $k$ factors require a positive-order bound. Their
positions among finite gauge factors and extensions cost
at most $(1+P_* n)^k$. For scalar and matrix exponential
differences sum the derivative bounds in weights §§2–3
before choosing each location. Thus the same polynomial
cost suffices even for many short network words.
For an incoming label or Wick entry use (5) of weights
and its pre-substitution derivative majorant. For long
deviations use the exponential chain rule there, retaining
the original summable log majorant in (4). The derivatives
of the extension multipliers on unflagged faces have
uniform scaled bounds per face. Combining by the Leibniz
rule, all these costs are bounded before the last
Gaussian integration by
$$
 [\,2P_*(1+n)(1+R+R_{\rm in}+r'+\rho_0^{-1})
                  (1+Z+t_\phi)\,]^{100(k+3)^4}.
$$
For example a differentiated gauge exponential needs
at most $k$ factors with $k+2$ local entries each,
each costing at most $P_*^{4(k+3)}$ times the size
bound. Across several exponentials the sum of their
derivative orders is still at most $k$. Apply the
same count to (5) of weights with the factorial
absorbed by $P_*$. These estimates use sums of
coefficient suprema. For the derivative of an entry
the majorant is the sum of its own unscaled derivative
bounds, so no division by a possibly vanishing entry
is involved.

Spend the reserved $\zeta/4$ on $Z^2+\|\phi\|^2$.
For $l=100(k+3)^4$, the supremum for $x\ge0$ of
$(1+\sqrt2 x)^l e^{-\zeta x^2/4}$ is at most
$(2+4\sqrt{l/\zeta})^l$, by maximizing $x^l$ times
the Gaussian. This proves (5)'s asserted bound.
Consequently for any $0<u\le1$ it suffices to take
$$
          0<\rho'_0\le
             \big[B_* e^u(1+L_*/u)^{L_*}\big]^{-1}                 \tag{6}
$$
in the outgoing gauge radius $\rho'_0/\sqrt\beta$.
Indeed every positive order costs at least one factor
$\rho'_0$, and $(1+n)^{L_*}e^{-un}\le
e^u(1+L_*/u)^{L_*}$. Decorate each primitive by
$e^{u|X|}$. The component now costs at most twice
the product of the decorated weights, even in the
sum of all derivatives. One may use a factor two
on every primitive instead. This proves the claimed
estimate for the **integrated** labels at fixed $k$.
It uses neither a gauge supremum of a raw inverse nor
an absolute moment depending on the number of fermions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
