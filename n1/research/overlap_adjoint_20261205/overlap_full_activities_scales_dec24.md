# Two consecutive integrations in one coefficient domain

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Use [integral §§1–4](overlap_full_activities_integral_dec24.md)
through **4038381d36b450d447eb3805aff36de5e654b2ac**.
The support size, radii and thresholds below are numerical
parameters of bounds. Neither the field nor its normalization
is changed.

## 1. Simultaneous choice

Take the same integer $J$ in the two finite polynomials
of [reserve (6)](overlap_full_activities_reserve_dec24.md).
Use the deterministic lists from (8) there with the extra
term from [center (2)](overlap_full_activities_center_dec24.md).
In particular the permanent coefficients at widths $1,3,9$ are
$$
                 \frac12,\qquad\frac1{40 M},\qquad
                              \frac1{800 M^2} .                     \tag{1}
$$
These values use the half retained outside all omissions.
They are lower reserves. They are not the measured gauge
stiffness of the output.

For both steps use [lift §§1–4](overlap_full_activities_lift_dec24.md)
first. These constants require no $J$. Fix these constructions
with all gauge derivatives through $k+3$.
The incoming kinetic matrices have margins $1/156$ on
the first support and $1/336$ on the **entire second**
input for the lifted references. The second output can
use margin $1/2016$ for its next lift on periods admitting
the next ternary map. Take $j\ge3$ sufficiently large,
so the stipulated periods admit all these tests. For
the gauge Hessians the two $M_0$ in reserve §3 are bounded
independently of $J$. Indeed the first is fixed. The
second uses absolute sums of the first $T_J$ rather than
the number of sites in its full range. Interior scalar
bounds and their occurrence in the second step are
specified by [weights §1](overlap_full_activities_weights_dec24.md).
There is no feedback from the second estimates to either
reference construction.

The incoming fixed scalar and matrix norms in weights §2
therefore have bounds $C_0$ and $1/s_0$ polynomial in $1+J$.
For the determinant in the first output this uses the finite
support of its second trace in weights (2) and fixed chunks
in its first. For the second input all derivatives through
$k+3$ of the incoming positive matrices are likewise bounded
by polynomials by reserve §3. The numbers of their incidences
and their diameters are polynomial in $1+J$.
For both steps the residual bounds $\eta$ of integral §1
are at most polynomials times $\sigma_*^J$, with
$\sigma_*<1$ the larger of the two upper bounds on $\sigma$.
This uses the unweighted finite estimates, including the
support of the combined entries.
Take in each step
$$
               T=\lceil(2J+2)/s_0\rceil
$$
for the long terms. The ranges, numbers of sites in the finite dependency
neighborhoods and finite gauge incidences for the terms in [join §3](overlap_full_activities_join_dec24.md)
are still polynomial. For instance their neighborhood sizes
are bounded by the fourth power of one plus twice the sum
of their successive ranges, with the finite incidence
multiplicities. The number of distinct short network
supports need not grow polynomially. Only their summed
norms enter, by integral §1. The construction of $B,L_1$ in rough §1
uses the local gauge forms, independently of the new
gauge threshold. Hence all choices for $P_*$ in integral
§1 are bounded by polynomials in $1+J$, **before** fixing
any field or source radius. Take one such integer $P_*$
for both steps, also at least $J+1$. Use the smallest
integer satisfying the stated lower bounds, with any
polynomial upper bounds as above used in place of the
quantities they dominate.

For legibility write $P=P_*$ in the following table.
The incoming bare test has field radius $P^{128}$ and
original tag radius $P^{-240}$. Keep the same original
tag radius in both steps. The field radius and gauge
derivative radius in a line are for its **output**.
Use $r'=2$ in the last line or replace two by any prescribed
fixed number $\ge2$ included in the preliminary bound $P$.
$$
\begin{array}{c|ccccc}
 \mathrm{step}& R&r'&s_{\rm out}&u&\Delta'\\ \hline
 1\to3 &P^{100}&P^{60}&P^{-4}&P^{-30}&P^{24}\\
 3\to9 &P^8&2&P^{-8}&P^{-12}&0
\end{array}                                                          \tag{2}
$$
Here $\Delta'$ prices omitted positive terms in the new
labels. For the gauge radius use integral (6), at equality,
first with $\rho_0=1$, then with the **actual** first output
value as $\rho_0$, and divide each resulting $\rho'_0$
by $\sqrt\beta$. The denominator in integral (5) uses
only these numerical radii before the division.
Use $s_{\rm test}=s_{\rm out}+3u$.
Then $s_{\rm test}D_0\le s_0/4$, $s_{\rm test}P\le1/4$
and on the second input $s_{\rm test}D_0<P^{-4}$.
For both steps increase $J$ until the following conditions
hold, and fix it before taking $\beta$ large:
$$
 P^{1000(k+4)^2}\big(e^{-J}+\eta_1+\eta_2\big)\le P^{-300}.
                                                                        \tag{3}
$$
Here $\eta_1,\eta_2$ are the two residual bounds. This test
terminates by the strict geometric rates and the polynomial
growth just proved. Increase $\beta$ so
$$
              P^{1000(k+4)^2}/\sqrt\beta\le P^{-300}                 \tag{4}
$$
and all the finite Taylor, support, threshold and period
conditions of integral (1) and lift §4 hold. In particular
$P^{100}\ge2P\cdot P^8$ controls the inherited face
functions. The thresholds are fixed as $\beta$ and the
periods increase.

## 2. Root bounds

Use (1)–(4) of integral, [join (2)](overlap_full_activities_join_dec24.md)
and [domain (4)–(5)](overlap_full_activities_domain_dec24.md).
In the first step the incoming singleton term at each site
costs at most
$$
            (1+P^{-112})^{12}-1\le24P^{-112}.
$$
Its new root count is at most $P$ and its support weight
at most $e$. The corresponding rooted Wick bound at the
first step is at most $P(P^{-68}+P^{-256})$. At the second
step the Wick bound is at most $P(2P^{-60}+P^{-120})$
for the displayed radius two. With a fixed larger radius
replace $2$ by at most $P$.

The sum of the optional short and long rooted bounds is
at most $P^{-100}$ by (3)–(4) and the choice of $T$.
Indeed $(1+P^{100})^{(k+3)^2}\le P^{101(k+3)^2}$ and
$(1+P^{60})^2\le P^{122}$. For an outgoing flag or a
large hard vector use (2) of integral. The unweighted
exponents per such seed satisfy
$$
 \begin{aligned}
 -P^{199}/4+P^3(1+P^{120})+P^{25}&\le-P^{199}/8,\\
 -P^{15}/4+P^3(1+P^2)&\le-P^{15}/8 .
 \end{aligned}
$$
Their summed root and support factors are bounded by
$2eP$. There are no incoming positive-term deletions
in the first integration. In the second the required
price per deletion is at most
$$
                 P^{17}+P^3(1+P^2)<P^{24}.                          \tag{5}
$$
Thus if the first output has (3) of domain bounded by
$P^{-30}/4$ at its stated exponent, its whole contribution
to the second primitive sum is bounded by $P^{-29}/4$.
The projection loses at most $D_0\le P$ in the root.
Its old weight covers the projected support, including
the neighborhoods for the incoming omissions.

Now use twice each displayed primitive bound to include
positive derivatives as in integral §4. There is room for
the further factor $e^{u|X|}$ there, since the tests above
used $s_{\rm out}+3u$. In each line the resulting sum at
$s_{\rm out}+2u$ is at most $u/4$. Apply the joining
inequality of domain §3 first with $u=P^{-30}$. This
proves precisely the first output estimate used in
(5), even with exponent $s_{\rm out}+u$. Apply it then
with $u=P^{-12}$. Both sums are absolutely convergent,
including the ordered derivatives at the stated radii.
On each finite torus the disjoint sum of components also
converges, by bounding it by the exponential of the sum
of their norms. This last finite-volume argument is for
the exact identity only. The local root estimates above
have no total-volume factor.

## 3. Resulting input

At every step use (1) of weights with $240\log p$ added,
the full output $W$, the exact local kinetic reference and
its compensating factors, and (1)–(2) here. This proves
at $0\le m\le1$ the estimate
$$
 \boxed{\displaystyle
  \sup_x\sum_{\substack{X\ni x\\\mathrm{output\ labels}}}
    e^{(s_{\rm out}+u)|X|+\Delta'|D(X)|}
      \|z_X\|_{r',\,P^{-240},\,\rho'_0/\sqrt\beta}
                                \le u/4 .}                           \tag{6}
$$
The sum is over all degrees, at all sites simultaneously.
The first output, on the entire compact image, is an
input to the second theorem using its own link functions
and coefficients. The second calculation needs only the
bounds on the displayed positive forms, the scalar family,
the lifted kinetic reference, the inherited $q_P$ and
the labeled interaction satisfying (6). It requires no
recovery of the first fine links. The omitted positive
terms are paid for even if a prescribed incoming link
tuple belongs to no small-curvature chart.

On the open patch where every outgoing face chord is
less than $R/\sqrt\beta$, all $q_P=1$ and every term
with $H\ne\varnothing$ vanishes. Only the ordinary gas
remains. Its full logarithm including the scalar term
has the bound $u$ at $s_{\rm out}$ for the interaction
part by domain §3. Add the regular terms of (2) there
without changing the vacuum constant. Away from this
patch no logarithm of the actual density has been used.

This proof is at the two stated widths. The large-field
threshold decreases, the field radius decreases and the
permanent coefficient in (1) decreases. The calculation
does not justify keeping these budgets on arbitrarily
many ultraviolet scales. The unintegrated estimates are
distinct from bounds on ratios to the original physical
vacuum after integrating all retained variables.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
