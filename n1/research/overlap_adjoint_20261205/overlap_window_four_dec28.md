# Two measured pairs at arbitrary resolutions beside two distant charged marks

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **b342ffdbf927e6e24399584b2c25411a37231ba0**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Borders (1)–(6)](overlap_window_borders_dec28.md)
  **abb3dd6279f794bf8fe8bf97120597322d28b53f**.
* [Endpoint §1](overlap_window_endpoint_dec25.md)
  **9c8fe481bdc96be0648e7b814fb8fcbeb39fa02f**.
* [Decay §1](overlap_window_decay_dec27.md)
  **2744ecf76ac37fc8f137dc6aca1c0f59a11a3952**.
* [Births (1)–(5)](overlap_window_births_dec27.md)
  **e8ac851cc4f28900c49ad6a8e7790190d3a6fef2**.
* [Birth §§1–2](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Linear (1)](overlap_division_linear_dec24.md)
  **46cb5a1bb46922831f48fca12c52cc5c390f9c41**.
* [Local (1)–(3)](overlap_division_local_dec24.md)
  **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**.
* [Connected (1)–(3)](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.
* [Tests §1](overlap_division_tests_dec24.md)
  **91e6fc7d795a6984db065e1c4855a78dffcd575b**.
* [Density §1](overlap_mixed_density_dec25.md)
  **d9614d156fe8705e2ec60d5159c7d216ebeb1789**.
* [Short (1) and Lemma 1(c)](overlap_short_distance_dec25.md)
  **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**.
* [Scalar §§1–4](overlap_division_scalar_dec24.md)
  **ada8435b94c8e452577f8dfbb943ba1707e3d01c**.

## 1. A uniform estimate with no distance between the two measured sites

Use the fixed-$L$ fit of Births and its delay, the large-$L$
choice $C_A L^{-3}\le\frac12 L^{-29/10}$ of Short, and one
fixed period. Use the raw centered source convention of Borders.
For signs $\sigma=\pm1$ at individual sites put
$$
   Z_\sigma(x;s)=\sigma\sum_{c=1}^3
           (e_{x,c,\sigma,0}B_s X)(e_{x,c,\sigma,1}B_s X)
                            \chi_s(x).
$$
Here $c$ is color, the two spins are partners, $\chi_s$ is the
good mask of Birth and $\chi_N=1$. At $N$ use $B_N=1$. Write
$$
           L_\sigma(f)=q_N\sum_{x\ {\rm fine}}f(x) Z_\sigma(x;N)
$$
with $x$ denoting physical position. Let $f,g$ be nonnegative
fixed smooth functions supported a distance at least $\Delta$
apart. Choose measured sites $y,z$ at levels $h,t$,
$1\le h\le t<N$, individually at distance at least $\Delta$
from both supports. No separation between $y,z$ is needed.
For any four signs we have
$$
 \boxed{\displaystyle
   0\le
     \left\langle L_\sigma(f)L_{\sigma'}(g)
                         Z_\tau(y;h)Z_{\tau'}(z;t)\right\rangle
       \le C_{d,\Delta,f,g}\,p_t\, L^{-29(t-h)/10}.}               \tag{1}
$$
Here and throughout $p_t$ can change by a fixed power of
$1+t+b_t+S_{x_t}$, which costs at most $C_\delta L^{\delta t}$
for every fixed $\delta>0$. The constants are independent of
the remaining cutoff, sites and levels. All four insertions
are on the same history. In particular (1) bounds the original
product, with **no** subtraction between the two measured sites.

The lower bound follows from Square (1) on the common rows.
This also bounds each individual choice of color lines by the
sum before integration, including when some lines are repeated.
One can retain one sign and any one of the original kernel
strata, or multiply by a bounded measurable function on all
links and choices at the cost of its supremum in the absolute
bound. The positivity used here is for the complete lines,
including their order and signs.

## 2. Rooted coefficient sums

Here is the upper bound. Give the four marks distinct commuting
labels with square zero. Enter the first two at $N$, the last
two on the left of the incoming ket at $h,t$, respectively.
The incoming exponents and packing can already carry labels.
At a new birth place the two raw letters ahead of the other
lists in Birth §2. This is legitimate also for a marked input:
the linear coefficient uses the same unmarked step as before,
and the mixed terms are obtained by taking coefficients of
the combined list. All labels are even. Charge modulo four,
the mask compensations, the open and contracted end bounds
and the rooted sums are exactly those of Birth §2 and
Connected §§1–3. The word identity in Birth §1 gives the stated
$B_s$ in every such letter, even across different births.
We keep the full extracted scalar with each label set on the
support recorded at its extraction, without local Taylor changes.

After evaluating $f,g$ use these two norms at level $s$.
For label sets consisting entirely of the fine marks use
the supremum over anchors of the sums in Connected (1).
For each set containing a measured label use the sum over
all anchors, denoted $D_s(A)$ for a label set $A$. Include
both regular and exceptional entries, with support exponent
two. Use the latter sum separately for extracted scalars
at that step. Scalars already extracted factor out and are
only multiplied back in the final exponential.

The following three bounds specify the counting.

1. For a fine mark alone the array norm is at most
   $C L^{-s}/(1+s)$ by Endpoint (2) and its signed
   version in Decay. The fine charged coordinate is a bounded
   reference direction by Births §1. A single scalar is zero
   by charge. For the two fine labels the array and the scalar
   before summing roots cost at most
   $C L^{-2s}(1+s)^{-3/2}$ by the same estimate, using the
   unsubtracted initial data. The total extracted scalar is
   bounded: any nonzero entry joining their two supports has
   $\Delta\le C(1+n)b_s a_s$ by Tests §1 for cover size $n$.
   When taking the unweighted scalar sum one can use
   $C_\Delta\exp(-c_\Delta L^{9s/10})$ from the support
   weight. This beats the $C_d L^{4s}$ roots and is summable.
2. For a set with a measured label the linear multiplier of
   the array, and separately of the new scalar, is at most
   $C_A L^{-3}$. Use Linear (1) at one prescribed mark
   and sum the input anchors, rather than counting $L^4$
   children at a fixed output anchor. This is the sum used
   in Short, Lemma 1(c). Requiring any fixed reserve of
   output cover for a final scalar estimate is also possible
   by Connected (2). Each new measured singleton, with
   the fixed factors of $h$ in the stencil units of Birth
   restored here as constants of the scheme, has bounded
   starting cost at just one site. The letter weight of
   that scheme is distinct from our level index $h$.
3. For a product formed in the connected step, the cost in
   the sum over anchors is at most a scale polynomial times
   the product of the input costs, using total sums for the
   sets carrying measured labels and the first norm for all
   others. Indeed root the connected count at any factor
   carrying a measured label. Its sum is taken once over
   all positions by the $U_j$ bound of Local §2. At the
   other factors the hit estimates use the per-anchor
   supremum (bounded also by the sum when specified).
   The cover, derivative and reanchoring costs are the
   ones in Local (3) and Connected (3). The multilinear
   estimate there allows separate input sizes and includes
   a new raw stencil. Only products over disjoint nonempty
   label sets are used, of length at most four.

The first item with smooth profiles uses the fixed profile
norms as constants. In the other two items one may always
record a fixed finite loss $p_s$ on a nonlinear step.
A factor of that size at every linear step would not suffice.

## 3. Propagating the finer measured label

Write $b=29/10$ in this section. Before the birth at $h$,
every set $A$ containing the $t$ mark satisfies
$$
                    D_s(A)\le C p_t L^{-b(t-s)}
                         \qquad(h\le s\le t).                      \tag{2}
$$
At $t$ the new mark enters alone. Take the estimate on the
combined lists for the first step. Every nonlinear product
contributing to $A$ has precisely one proper factor containing
the $t$ mark. The others use item 1 of §2. Induct on the
size of $A$. The recurrence to $s$ is thus bounded by
$$
        \tfrac12 L^{-b}D_{s+1}(A)
                         +C p_t L^{-b(t-s-1)}
$$
for a nonsingleton, using the already proved bounds for
proper subsets and enlarging the polynomial a fixed number
of times. After division by $L^{-b(t-s)}$ the homogeneous
ratio is $1/2$ and the forcing is at most $C L^b p_t$.
This proves (2). The singleton uses just the linear step.

The scalar newly extracted at $s$ with that measured label
has the bound (2) too. When there is no fine label its
charge is two modulo four and it vanishes. Otherwise a fine
label and the measured site occur on the same support,
so the same distance argument as in §2 gives the additional
factor $C_\Delta\exp(-c_\Delta L^{9s/10})$ on the scalar
sum without its cover weight. In particular the sum of
these scalars on $h\le s<t$ costs at most
$$
       C p_t L^{-bt}\sum_{s\ge0} L^{bs}
                            \exp(-c_\Delta L^{9s/10}) .
$$
This step prevents the loss of the entire contraction factor
when a scalar leaves the step recursion early.

At $h$ insert the other measured label at bounded raw cost.
If $h=t$, enter both together and use (2) with zero width.
Below $h$ use the same induction with multiplier $1/2$
after rescaling the array by $L^{b(h-s)}$. For sets carrying
the $t$ mark keep the additional factor $L^{-b(t-h)}$,
which appears in exactly one factor of every nonlinear
product forming the set. Every product here has a measured
factor and hence has at least one copy of $L^{-b(h-s-1)}$
from the preceding level. This proves
$$
 D_s(A)\le C p_t L^{-b(h-s)}
             \begin{cases}
             L^{-b(t-h)}&\text{if the $t$ mark occurs},\\
             1&\text{otherwise}
             \end{cases}
                         \qquad(0\le s<h).                         \tag{3}
$$
These are again sets with at least one measured label.
The new scalars have the same estimate and can now be summed
without a distance gain. If $h=t$ the two names still denote
distinct labels.

At level zero expand the regular exponential, packing and
the saved scalar exponential in the four labels. Use the
terminal bound of Density §1 at fixed $d$ on the unmarked
coefficients, with a finite sum over the positions at zero
for item 1 of §2. Its absolute estimate uses the operator
norms of the slot strings and all branch sums before the
last bra. It applies to the finitely many marked factors
with the costs just established. Exactly one factor in
each contributing partition has the $t$ mark, with cost
$C p_t L^{-b(t-h)}$ including the case of an earlier scalar.
All others have cost at most $C p_t$. This proves (1)
after increasing the fixed polynomial.

## 4. Application to the exceptional event of Borders

Apply (1) to $I,J$ in either order using nonnegative smooth
majorants on separated envelopes. The other two measured
sites are near $P$ in the notation of Borders §4, hence have
the required distances for large $q_1$. Take their two lengths
in decreasing order $A=a_h\ge B=a_t$. Restore the physical
powers of all four measured slots. The bound on one site
pair including the two fine sums is then
$$
       C p_t A^{-3} B^{-3}(B/A)^{29/10}
                   =C p_t A^{-6}(A/B)^{1/10}
                   \le C' A^{-6}(AB)^{-1/5}.                     \tag{4}
$$
For the last inequality use $p_t\le C B^{-1/10}$ and bounded
$A$. The color sum in (1) is sufficient for every line pair
of the lists in Borders. The masks $\chi_h,\chi_t$ multiply
both coordinate rows of a line and square to themselves.
This proves Borders (6) for these rows. The second line of
Borders (5) thus goes to zero with that choice of resolutions.

Only the first line of Borders (5) remains in that test.
It involves a polynomial whose mixed coefficients can have
either sign. No estimate on their cancellation follows by
summing the positive upper bounds above.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
