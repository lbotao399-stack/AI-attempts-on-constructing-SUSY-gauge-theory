# Joint bounds for failures on different levels of the same history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **39c19ddedf180105a3d7aa770bd7a7f7a1dfe9a5**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use November §§7, 10–12, 118–120 and 126 with the following inputs.

* [Block (1)–(6)](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.
* [Step §§1–3](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Startup (1)–(2)](overlap_occupied_startup_dec24.md)
  **71c4234fcddd2237c65bbe7ace0651e1700e4e4d**.
* [Integrand (1)](overlap_occupied_integrand_dec24.md)
  **2d7533f6e81eb64d8a9b608248764072445d4367**.
* [Integration §§1–4](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Components (3), §5](overlap_occupied_components_dec24.md)
  **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.
* [Local (1)–(3)](overlap_division_local_dec24.md)
  **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**.
* [Restricted orders §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Sites (4)](overlap_division_sites_dec24.md)
  **7f037e7b00c8360ffa27dfb527c7d95d375278cd**.
* [Marks (1)–(3)](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Products (6)–(7)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Retained (1)–(3), §4](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Reflection §4](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Limits (1)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.


## 1. Flags on the original draws

Use the history and units of Block. In particular $t$ is the
fixed output level, $d$ the fixed period and $N$ the microscopic
level. Use $m_r=a_0/a_r$, $M=m_N$, $x_r=x+(11/(3\pi^2))\log m_r$,
$y=x_N$, $S_r=\exp((\log\log x_r)^2)$,
$b_r=\lceil(\log x_r)^2\rceil$ and $L_r=m_r/m_{r-1}$.
The parameters of Step are fixed before the limits, with its
permitted increases of the finite lists.

Fix $0<\gamma<1$ and a finite $B>0$. At any subset $\mathcal R$
of the levels $t<r<N$ with $m_r\ge M^\gamma$ take deterministic
sets of sites $D_r$ of cardinality at most $y^B$ at those levels.
Write $F_r$ for the indicator that **at least one** of those sites
is a flag of Startup on the actual field at $r$. Thus one of its
incident plaquettes violates the chord test at $S_r/\sqrt{x_r}$.
The entire sequence of sets can depend on all the numerical
positions in a summand. The field at $r$ is kept until this test
is made.

For a bounded number of prescribed original centered coordinates
$I$, the output vector $T_{I,t}$ of Retained satisfies
$$
 \boxed{\displaystyle
  \mathcal Z^{-1}\int
      \prod_{\substack{r\in\mathcal R\\\mathrm{levels}}} F_r\,
                              \|T_{I,t}\|\,d\mu
       \le C_{t,d,I}\, y^{C_I}
           \exp\left(-2\sum_{\substack{r\in\mathcal R\\\mathrm{levels}}}
                                              S_r^{3/2}\right) .}     \tag{1}
$$
The constants are uniform in the positions and in $\mathcal R$.
No distance between the sets is required. In particular take
all $r$ in an interval of length at least $c y$ in $\log m_r$,
in the stated range, allowing the two end jumps. Its number of
levels is at least $c' y/(1+\log(1+\log\log y))$ by Step (3).
Since $x_r\ge\gamma y$, the right side of (1) then beats
$M^{-A}$ for every fixed $A$.

Here is also the signed estimate needed in applying this result.
Use the actual unmarked integration at some level $l$, $t<l\le N$.
Allow a sum of marked increments as in Local §1. They can have
any fixed external parity with the corresponding ordered sources.
Each entire monomial, including its source, is even. Use the
two moments and six derivatives of Restricted orders, and the
value norm on the actual exceptional supports with their tests.
Use positive radii and the **total** sum of costs of increments,
over all anchors and all nonempty labels, with cover exponent two.
The same conventions apply to an extracted scalar exponent, kept
separately. For sufficiently large fixed $t$, take the sum of
these input costs at most $y^{-2}$.

At levels $r\le l$ in $\mathcal R$ insert either $F_r$ or
$1-F_r$, with $F_r$ required on a subset $\mathcal F$.
After integrating to $t$, the exterior coefficient measure
on the field and tags at $t$ and all remaining draws has
total variation, in vacuum units, at most
$$
   C_{t,d}\,
        \exp\left(-2\sum_{\substack{r\in\mathcal F\\\mathrm{levels}}}
                         S_r^{3/2}\right)                          \tag{2}
$$
in the sum of coefficient norms at the input radii. The very
same bound times $C_{t,d}\eta$ holds for the difference due
to a specified additional sum of cost $\eta$ within the
allowance. Products here are formed with the actual packing
restrictions. The estimate includes dropping selected terms of
the increment arrays **before** forming the product, with the
same bounds on the remaining arrays. Selected regular terms
must retain their short scalar zeros and gauge symmetry.
An input already in the scalar exponent just passes outside.
The assertion is for a perturbation of the fixed integration,
with the original scalar, waves and coupling adjustments.

## 2. Multiplication at a level

Keep the set $J$ of assigned flags of every packing entry
on $X$ in Startup. Use a commuting variable $z_r$ with
$z_r^2=z_r$ at each tested level. Multiply **each** packing
entry, with or without earlier sources, by
$$
            1-z_r\,{\bf1}_{\{J\cap D_r\ne\varnothing\}} .            \tag{3}
$$
On an allowed packing the assigned sets are disjoint and
have union equal to the actual flag set. Thus the product of
(3) is $1-z_r F_r$. The idempotent variable just records the
two evaluations at zero and one. It does not count the number
of hits. This argument applies pointwise also in the presence
of an inserted exceptional entry. The exponential and the
reference in Integrand are unchanged.

For a polynomial reduced to degrees zero and one in $z_r$ use
the sum of absolute coefficients at a radius at least one.
The norm of a product is bounded by the product of norms
because $R\le R^2$ for that radius $R$. For several such
variables apply this in all of them. Thus all the exponential
divisors, tree estimates, signs and ordering rules from Marks
remain available. No nilpotence of such a variable will be
used. The physical labels remain square zero. Carry the
constant coefficient of the **whole** label algebra as the
original unmarked data. For instance a term containing only a
$z_r$ is treated as marked.

Initially charge the new $z_r$ at radius one. Let $U$ be the
incoming total nonscalar cost. The additions to it from
already marked packing entries are at most $U$. From unmarked
entries they are at most
$$
     |D_r|\,C'_j\exp(-c'_j S_r^2)\le e^{-4S_r^{3/2}} ,             \tag{4}
$$
at sufficiently large $N$. Here $C'_j$ and $1/c'_j$ are
fixed-ratio constants, using both adjacent indices. Indeed the
exponential estimate of Integration §1 on output packing
coefficients persists through the changes in Step §3
(the paragraph after (8)), at the requested cover exponent.
Its finer reference value of $S$ is at least $S_r$. The hit
at a specified site includes all assigned sets containing
that site. Step (3) and $x_r\ge\gamma y$ give the last
inequality for every fixed $B$. No enlarged support including
the other sites of $D_r$ is used in (4). The full Boolean test
is recovered only after the algebra operation on all entries.


## 3. The increase of radius after integration

In the step $r\to r-1$ first work at the new radius one,
with all earlier radii held fixed. We can take the following
two bounds for the total cost of the new increments and the
scalar extracted on this step, excluding any previously
extracted scalar. Put $U'=2U+e^{-4S_r^{3/2}}$ on an inspection.
$$
 \begin{array}{c|l}
 \text{all terms} & U'/16\\
 \text{terms containing }z_r & e^{-3 S_r^{3/2}} U'
 \end{array}                                                       \tag{5}
$$
Without inspection take $U'=U$ and just the first line.
Both bounds apply when $U'\le x_r^{-1/4}$. The first is
required only on sufficiently late levels, ensured by the
choice of $t$.

For the first line use the total-root version of Restricted
orders (4) and Retained (3). A single occurrence costs at
most $C_j L_r^{-3}$ plus its nonprincipal error, including
the extracted value. This follows for odd parity by the
$7/2$ bound and for even parity by the weight-three bound.
At least two occurrences use the total sum for the first,
the hit for every other and the convergent series of
Products (7). The hit at exponent one is bounded by the
total cost at two. Hence, with $p_{r-1}$ a scale polynomial
of Step (4), this part is bounded by
$$
  U'\sum_{\substack{q\ge1\\\mathrm{additional\ occurrences}}}
                     (p_{r-1}U')^q .
$$
The tree divisor used here is the divisor **before**
multiplying or reducing any coefficient variables. In a
rooting with a choice among $q+1$ incident vertices, absorb
$q+1\le2^q$ in the constant. This proves the bound by
ratio choice and delay. The same argument with one input
difference telescoped in each multilinear term proves the
corresponding Lipschitz bound, allowing for both endpoint
norms in $p_{r-1}$. One can impose the displayed $1/16$
for both by first requesting $1/64$.

For the second line every contributing term contains at
least one **incoming packing entry** bearing the new
$z_r$. Its assigned set is nonempty. Use the compulsory
seed estimate of Local §2, the paragraphs immediately
following (3), with Components (3), Integration §§2–4
and Marks (1). In detail, in the component meeting that
occurrence an incident nondefault plaquette has to be
included before discarding restrictions. The seeded
product has gain $e^{-c'_j S_r^2}$ with a spare positive
fraction of the rate. Keep one such fraction for the
component, then use the ordinary bounds on all its
other vertices and the original reduced rates. This
works also with companion terms and several occurrences
using one product. The value norm at its hard arguments
is unchanged. The single regular principal term has no
such input. After the first sum, every term at the next
sum bearing the new variable therefore contains a vertex
with the reserved gain. Follow one such vertex through
the intersection logarithm, restoration of exclusions,
changes of masks and scalar extraction. In particular
a term from a regular cluster excluded by a packing is
counted when it has the variable in either member.
The number of choices in the positive bound uses one
rooting at each sum, or one extra factor $q+1$ as above.
Thus these terms together cost at most
$$
          p_{r-1}\exp(-c''_j S_r^2)\,U'
               \left(1+\sum_{\substack{q\ge1\\
                         \mathrm{additional\ occurrences}}}
                                  (p_{r-1} U')^q\right).
$$
The same proof works with one telescoped input difference.
If the difference is in a different component from the
one with the seed, keep the gain there and root the
joined sum at the difference. Two vertex choices cost
at most $(q+1)^2$ for $q+1$ inputs. All fixed changes of
rates and scale polynomials are among the finite
requirements of Step. This proves (5). In particular
only **one** seed payment in this step has been used
for the new variable, however many times it occurred.

Now raise its radius to $\exp(2 S_r^{3/2})$, leaving it
there. By (5) and reduction to degree one the cost of
all increments and the new scalar is bounded by
$$
             U/2+e^{-4 S_r^{3/2}} .                                \tag{6}
$$
The corresponding cost of a difference is at most half
its input cost. No additive term of (4) occurs in that
difference. Already extracted scalars have no new
variable. Absolute convergence at the indicated norms
justifies the reduction and the identities by first
truncating the connected expansions as in Components
§5. In particular evaluating at $z_r=1$ takes place
on the integrated coefficient of (3). There is no
change of the action in a fitted recursion.

There are at most $C y$ levels. On the inspected range
the sum of the additions in (6) is smaller than any
fixed negative power of $y$ by $x_r\ge\gamma y$.
Thus the smallness used in (5) holds inductively,
also below the last inspection. The sum of the
extracted scalar costs is bounded by the geometric
sum of (6). The same is true for the differences.
At $t$ the unmarked absolute exponential and packing
sums, with their scalar and division by $\mathcal Z$,
have fixed cost $C_{t,d}$ by Retained §4 and Reflection
§4. The new terms cost at most the exponential of
their total sums. For a difference use one telescoped
occurrence. A required $F_r$ uses minus the coefficient
of $z_r$, gaining the reciprocal radius. The clean
test evaluates at one with norm at most one. Applying
these operations gives (2), including its difference
estimate.

## 4. Return to the absolute value

For every sublist of $I$ use the positive paired readings
of Block (2) on the original links, including the
complete output at $t$. Enlarge to the color sums
there, and insert the corresponding entire product
as in Block §2, or use one label per pair. For the
latter take radii $y^{-4}$, lengths zero and the
raw first push of Sites §2 and Retained §2. The
total cost after the first step, including its
scalar, is at most $y^{-2}$ for a bounded list and
sufficiently large $N$, by Step (3)–(4). This estimate
does not depend on the distances. A test at $N-1$
is inserted just after that step. Use (2) and
the complete-line norm at $t$. The price of the
radii is only $y^{4|I|}$. For the empty list
use (2) directly with no initial increment.
Cauchy–Schwarz in $d\mu$ restricted by the same
indicators on both factors proves (1). This last
argument relies on the original positive readings.
No sign is required of a modified packing entry.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
