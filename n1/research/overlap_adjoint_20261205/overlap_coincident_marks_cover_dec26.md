# Decreasing the initial cover weight for a single extended insertion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the support projection (11.6)–(11.7), real marginal
(12.6)–(12.9), Lemma 12.1 and (12.14) on manuscript
pp. 140–141, 154–160, with the adjoint and variable-ratio
bounds below. The measure and the insertion are unchanged.

* [Source (4)](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Short §§1–3](overlap_coincident_marks_short_dec26.md)
  **0b96b8700d3fddc70fd4a95ace221cf8b8d4e113**.
* [Connected (1)–(3)](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.
* [Spin Gaussian §§2–4](overlap_spin_gaussian_dec25.md)
  **212e71e34a99046ca939b7b14b8947b2d1f4d4d5**.
* [Components §§3–5](overlap_occupied_components_dec24.md)
  **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.
* [Integration (3)–(7)](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Columns §2](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products (3)–(9)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Local §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Limits (1)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.

## 1. Additional lengths

Use exactly the real trajectory, hypotheses, marks, and
retained-output convention of Short. In particular $s,d,u$
are fixed, $a=a_N$, $M=M_{0,N}=a_0/a$ and
$y=x_N=x+(11/(3\pi^2))\log M$. Take
$$
                  h_c=\lceil y^{4/3}\rceil .
$$
For the part of Source (4) with $\max(l_z,l_{z'})<h_c$
we have the same estimate as Short (1),
$$
 \boxed{\displaystyle
       \left\|D_{\alpha\beta}\big|_{\max(l_z,l_{z'})<h_c}
                   \right\|_{\rm TV}
                       \le C_{d,s,u,\epsilon}a^{1-\epsilon}.}       \tag{1}
$$
Restriction here is in the ordered site sum. The assertion
includes the full centered output and bounded numerical
multipliers of Short. In particular the assertion is uniform
on the annulus missed by Short up to this length. The
new ingredient is a one-occurrence estimate whose cover
exponent need not be fixed at the first step.

Keep the even square-zero variable of Short and call a term
distinguished when it carries that variable. Its support
includes all the same arguments and negative tests. At
level $r$ let $n$ be the connected $b_r$-ball cover size
of this support, $b_r=\lceil(\log x_r)^2\rceil$. In the
distinguished total sum over anchors of Connected (1)
use the cover weight $e^{\lambda_r n}$ with
$$
       \lambda_r=\min(2,\,2^{N-r}y^{-2/5}),\qquad
       m=\lceil\log_2(2 y^{2/5})\rceil .                            \tag{2}
$$
Use precisely the evaluated six derivatives and second
moments of Local §2, with the unchanged slot weights and
value norm on exceptional entries. Keep the extracted
scalar at its step of extraction. All other entries
use their original norms. In particular there is no
smaller cover exponent in the construction of the physical
current or its inverse, in either fit, or in any unmarked
input hypothesis.

On the first $m$ steps $r+1\to r$,
$$
 x_r\ge y-\frac{11}{3\pi^2}m\log\!\left(
                      \max_{N-m<l\le N} L_l\right)\ge y/2
$$
eventually, by Step (3). Also $N>m+s$ eventually, since
$y-x$ is the constant $11/(3\pi^2)$ times the sum of
the $\log L_l$, each at most $C+\log(1+\log\log y)$.
Thus any fixed product of step polynomials from Step (4)
on one of these steps is bounded by $C_\delta y^\delta$
for every $\delta>0$. The volume of a $b_r$-ball has the
same bound. We will use rough estimates only on these $m$
steps.

## 2. The tree sums with one different weight

For the first $m$ steps take $r$ as above and put
$\lambda=\lambda_{r+1}$. In each of the connected sums
of Integration §4, root the tree at the unique distinguished
occurrence or component. Other factors can include the
two physical marks, separately or together, provided
they are disjoint from the labels already used. At any
of these sums the **other** site hits, with all required
fixed cover increases, have bounds
$$
                 B\le C_\delta y^{-1/2+\delta}
                      \quad(\delta>0).                              \tag{3}
$$
In fact the unmarked bounds are $p_r x_{r+1}^{-1/2}$
by Integration §4 and Step §2, with $p_r$ a scale
polynomial, and the seeds and tails have their own
stronger gains before use. In particular the energy
charges are assigned only to the actual seed products
and distinct tail groups of Spin Gaussian §3. Companion
copies retain their own incoming weights. For an input
carrying a nonempty physical subset, Products (6)
gives per anchor at most $C M_{0,r+1}^{-1/2+1/10}$,
in fact $C M_{0,r+1}^{-1+1/10}$ on the pair, before
the scale polynomials of the hit conversion and the
step. At the bare start the compact clovers on failure
can additionally cost a fixed power of $y$ at this
fixed order. All these quantities are below $y^{-K}$
eventually for any fixed $K$, since $\log M_{0,r+1}$
is bounded below by a positive constant times $y$.
Use the absolute joining estimate of Marks §3, also
for the pure marked terms at the intervening sums
of the step. There are at most two physical labels,
so the bounds with scale polynomials before restoring
the fixed powers continue to give (3). Deterministic
scalar exponents are factored out of the integrations.
No estimate of their separate bare absolute sums is
asserted in (3).

Here is the precise tree cost at a distinguished support
of cover $n'$ in the current sum. Use the positive recursion
of November (12.11)–(12.12) with a fixed spare unit on
the ordinary vertices. The total weighted cost for a
child at a specified site including all its descendants
is at most $B$ with that unit included in (3), by
induction using $C(1+b_r)^4B\le1$. The children of the
distinguished vertex consequently cost together at most
$$
     \sum_{\substack{q\ge0\\\mathrm{children}}}
           \frac{(C(1+b_r)^4 B n')^q}{q!}
       =\exp(C(1+b_r)^4 B n')\le e^{\lambda n'} .                    \tag{4}
$$
Use $b_{r+1}$ at an input merger, with the same inequality.
The last bound follows from (3), taking for instance
$\delta=1/40$ and absorbing the ball volume into
$C y^{1/40}$, since $\lambda\ge y^{-2/5}$.
An arbitrary fixed small positive multiple of $\lambda$
would work as well. The root's position is already
summed, with no counting of its children as independent
choices of its own support.

For the first integration, distinguish the full incoming
factor, including its slot decorations, even if it is
the companion of (11.6), a forced entry, or grouped at
one physical tail representative. The latter grouping
uses the event gain once. If the group includes background
factors, their bounded multiplicities per representative
are just those of Spin Gaussian §3, and all other
inherited factors of the group retain their own weights.
More explicitly one can keep the tail representative
and its required background product as an ordinary
vertex, joining to it every inherited occurrence at that
representative by an intersection edge. When the
distinguished occurrence itself supplies the only tail
test one may omit that gain. The choice of its representative
has at most the size of its full protected list of
arguments as multiplicity, by the ordered telescope after
(11.7). An incoming packing entry is similarly incident
to the actual seed product. The sum over its old assigned
sets already belongs to the input. Required seed
placements use (12.10), including their own margins.
The individual hard values are not divided by the seed
probability.

Use the repeated-occurrence count of Lemma 12.1. In a
term containing the extra variable exactly one vertex
contains it, even in the exterior product. Numbering it
first leaves $1/q!$ on $q$ other occurrences after
the multinomial combination. In the regular logarithm
(12.14) the alternating graph sum is bounded by spanning
trees rooted at that vertex. In restoring the excluded
clusters a cluster meeting several flagged supports
occurs once. Root at the distinguished component or
the omitted cluster carrying it. The same counting
applies to mask changes and the initial merger in Short.
The nonzero tests and distinctness conditions are
relaxed only in the majorant. They determine the
original disjoint collections upon restoration.

The cover of a union along intersections is bounded by
the sum of the covers. Thus requesting an output weight
$e^{A\lambda n'}$ at one sum costs at most
$e^{(A+1)\lambda n'}$ on the distinguished root before
the sum by (4), with fixed reserves on all ordinary
vertices, since $\lambda\le2$. Derivative transfer
and the size polynomial on a sum cost at most another
one such increment on the root, a fixed reserve on
the other vertices and a factor polynomial in
$1+\lambda^{-1}$ times a scale polynomial. Indeed for
a fixed integer $q\ge0$ use
$$
 (1+n')^q\le C_q (1+\lambda^{-1})^q e^{\lambda n'} .               \tag{5}
$$
One can apply this to the sum of covers at once,
using the stronger ordinary reserves. The seed counts
in the size polynomial can use the same fixed seed
gains. We use only the fixed derivative order six
and second moments on the whole tagged expression,
so the degree of each of these new polynomials is
bounded independently of $r,j$ with $j=J_{r+1}$.
The caps and other high orders needed to establish
the unmarked inputs in (3) are independent of this
change. Products of scale polynomials occur on one
sum or in the hit (3). No power of $\lambda^{-1}$
per ordinary child occurs.

## 3. The real one-step integral

We justify that the support costs just counted are
sufficient for the remaining factors involving the
distinguished occurrence. Write $L=L_{r+1}$. There
is a fixed finite number of the sums in §2 in a step,
including scalar extraction and its mask correction
of Marks (2). For (2) we need at most $2\lambda$ on
the output. It suffices to supply $A_0\lambda$ on
the initial projected occurrence, for a fixed $A_0$
chosen before $L$, allowing all intervening increases
and the integrated size polynomial. The ordinary
vertices can use the fixed list of exponents of Step
with the corresponding increases. As in Step §1 take
these finite reserve requirements before the ratios,
on both possible neighboring choices, with no change
of any numerical field factor.

On an old support of cover $n$, $k$ slots and additional
kernel length $l$, the projected occurrence costs in
cover at most
$$
              C_j(1+n/L)+C_j k+C_j l/b_r .                          \tag{6}
$$
This is Components (2), Step §2 and November (11.7),
including guards, all tests even on zero branches and
the full query lists of (11.6). The common rectangular
hull is required only on the short inputs where its
projected cover is bounded. The support along longer
walks uses their neighborhoods. Since $A_0 C_j/L$
can be taken below $1/4$, the $n$ term in the exponent
costs at most $\lambda n/4$. Use another part of
$\lambda n$ in (5) for old-cover polynomials.
The constant, slot and length terms are no greater
than in the ordinary proof at fixed exponent
$2A_0$. In detail the length cost is paid by the
kernel rate after delay. With input slot weight
$h_{r+1}$ at both ends and the two-sided contraction
sum $b_L$ of Integration §4, the per-slot cost before
the fixed cover factor is
$C_j L^{-3/2}+2\sqrt{b_L}/h_{r+1}$.
This uses the actual signed target and list at each
send, including the extra raw list at the first step.
The slot bound with the cover cost is less than $1/2$
by the ordinary choices. Only six factors can be
differentiated and lose that bound. Powers of $1+k+l$
are absorbed by the remaining slot and length gains
as in Integration (5)–(6). Reanchoring uses the same
fixed powers, paying (5) once for each of the finitely
many diameter estimates. On output one may lower the
slot weight to $h_r$.

A potentially larger loss would be a constant raised to
the dimension of the Gaussian marginal. Use **real**
fitted values here. The marginal on the whole read
list, with all crossing rows, is a probability law.
In Integration (3) the actual modulus ratio is exactly
one by taking $\operatorname{Im}\beta=0$. Using its
upper bound for the complex disk would not suffice
with (2). On a regular output keep all hard links in
the held coordinates of (12.6). The Jacobians there
cancel on returning to the real Gaussian variables.
The derivative of the marginal density divided by that
density through order six costs one polynomial in
the component size and scales times $(1+|Z|)^{12}$,
where $Z$ is the retained Gaussian list. Its second
moment cost is polynomial by the uniform covariance
bound of Integration §3 and the dimension count
in (3) there. The principal input differentials use
whole direction arrays of the old norm. The product
of guard profiles is at most one and at most six
positions receive derivatives. For hard predicates
use the held values, and on flagged output use only
the value bound. The ratio fourth moment and the
tail fourth norm in (12.9) use the sums of their
selected weights and distinct physical events as
in Spin Gaussian §3. Neither uses a dimension price
for unused entries of $Z$. The comparison changes
supported at seeds keep their old charge per seed.
Frozen Haar coordinates and compatible instructions
have the original normalized laws. This recovers
the needed integrated estimate with only (5) on
the distinguished size and the fixed reserves on
the other sizes. It is important here that the
held list is taken once on each component.

Thus the sum of the new distinguished array costs,
including the new scalar, is bounded by
$$
                   C y^C
$$
times the sum of the incoming distinguished costs
on all sublists of the two physical marks. Indeed
the new powers of $1+\lambda^{-1}$ in (5) are
bounded by fixed powers of $1+y^{2/5}$. All other
one-step polynomials obey Step (3)–(4) or are
fixed powers of $y$ on this restricted list.
This estimate is linear in the sum because the
extra variable has square zero. Smallness of
its own norm has never been assumed. The positive
series with this one insertion converge at each
fixed regulator by the same tree bounds with
a factor two allowed on ordinary activities.
The underlying coefficient identities follow
by the usual finite truncations of the two
connected sums. Earlier extracted scalars pass
outside each subsequent step.

## 4. Cost over the levels

At $N$ use the actual two-letter singlet of Short §2
with $h_c$ in place of $h_*$. There are still at most
a fixed polynomial in $y$ possible second endpoints,
link and moment costs and choices at a hit. The initial
failed-stencil merging can be performed directly with
(4), since the other packing and physical increments
have their original hit bounds. The one extra occurrence
uses a fixed multiple of $\lambda_N$ on its cover,
including the fixed spare multiples for the size
polynomials and the merger. The original core of
the sum therefore costs at most
$$
       C(d/a)^4 (u/a)^{-5}\, y^C
             \exp\{C\lambda_N(1+h_c/b_N)\}.                        \tag{7}
$$
The connected walk cover uses a numerical constant
as in Short. Even multiplying this constant by any
fixed-ratio constant admitted by Step (3) would
suffice. No other term has a growing initial stencil
on this list.

The extra logarithm in (7) is bounded by
$C(1+y^{14/15})$, since $4/3-2/5=14/15$.
The $m$ rough steps, including accumulation of
their scalar bounds, cost at most
$(1+C y^C)^{m+1}$ with logarithm at most
$C'(1+\log y)^2$. Both logarithms are $o(\log M)$.
At $N-m$ we thus have for every $\delta>0$
a bound $C_\delta M^{-1+\delta}$ at the full
exponent two, including all physical subsets.
The retained scalar bound also has that size.
From here use Short §3 without any further change
to the norms. In particular the total-root linear
estimate has no child count and the pure physical
scalar is restored with its original compensations
in Limits (1). This proves (1).

The only use of the new exponent was in a majorant
for one connected term at a time. The fixed supports,
masks, alignment, physical counterterms and actual
multipliers in (4) of Source were left unchanged.
The range from $h_c$ up to $D_*=\lceil y^6\rceil$
still requires another argument.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
