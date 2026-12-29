# Several trapped lines in a cell at arbitrary rank

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2, XuGap U08–U09.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/05db131ed28ed136e584dfea0909fba9e9954572).

## 1. Tests on the lower energy sets

Use the actual conditions and costs of [Setting](setting.md),
the single window $V_b$ of [Variants §1](variants.md),
the parameters of [Tilt](tilt.md) and the nested site sets
$H_j$ of [Collision](collision.md). Fix
$$
       J_*=\lceil(33+4M)/17\rceil,\qquad
       r_*=2J_*-1,\qquad \delta=1/(64M^2).
$$
There is **no spectral test at all** on histories with
$H_{J_*}\ne\varnothing$. On the rest impose one of the
following two alternatives for each required marked or
unmarked estimate. In either case put
$B_j=B\setminus H_j$ for a ball $B$ of radius $64h$
about a lattice site. Count ranks over the quaternions
unless a complex dimension is specified.

1. For each $B$ and $1\le j\le J_*$ assume
   $$
       \lambda_{2j}(V_b,B_j)\le\delta/J_*^2 .                       \tag{1}
   $$
2. For each union $A$ of at most $M+1$ such balls,
   each constituent $B$ and $1\le j\le J_*$, allow
   a sum $D_{B,j,A}$ of at most $2j-1$ chiral
   quaternion lines supported in $B_j$, with
   $$
       \|(1-\Pi_{D_{B,j,A}})\mathbf1_{B_j}v\|
          \le\Gamma\|\mathbf1_{A^c}v\|\qquad(v\in V_b) .            \tag{2}
   $$
   Use $1\le\Gamma\le C_*$. The finite singular value
   test of Variants §4 works here with index $2j$.

There is no compatibility condition between the choices
for different $j$. These are tests on **cumulative**
lower sets, as opposed to a bound on each layer
independently. Thus in a ball disjoint from $H_2$,
one can for instance have **three** completely trapped
quaternion lines in $H_1$ if no further cold directions
are present. Both alternatives allow any total rank
across the torus. With a separate rank bound or broad
conditions, even the list of tests can be shortened
as in §6.

**Conclusion.** On these events [Transfer (4)](transfer.md)
and the physical comparison in its §4 hold to all
the stated orders. The projected positive inputs in
its §3 hold on the inner window below. All constants
and gains are in the sense of Setting. In particular
the indicator of an arbitrary subevent may stay on
the left. We first dispose of the high action event
and then prove both versions at once.

## 2. No geometric loss at high action

Let $\mathcal E=\{H_{J_*}\ne\varnothing\}$. On
$\mathcal E$ take the entire tensor of the original
$W(I;\cdot)$ on all ordinary complex coordinates,
the mark uncut. Apply [Packets (3)](packets.md)
using only single labels, each at a physical
coordinate and each with both choices of spin member
in the majorant. There are no separations at all.
In a term of the square, let $l,m-l$ be the numbers
of ordinary labels on the two sides, $m\le M$.
Multiply the norm by $\mathbf1_{\mathcal E}$ and use
Cauchy–Schwarz under the actual integration, keeping
$\mathbf1_{\mathcal E}$ **on both sides**. By
[Collision (4)](collision.md) the integrated norm
contributed by this term is at most
$$
      P_N a^{17J_*/8-4-\lfloor l/2\rfloor
                   -\lfloor(m-l)/2\rfloor-2\epsilon(M+1)}
                  \le P_N a^{1/16}.                               \tag{3}
$$
The proof for the mark uses (2) of Collision on just
the side containing it. No additional free site with
unit cost is inserted on that side.
Since $\log(1/a)\sim N\log L$ and $u=o(N)$,
this gain is stronger than required. Use this full
tensor directly on all heights by the first bullet
of Transfer §2, with no high-edge expansion.
Projection to any smaller spaces is a contraction.
This proves the claim there, including for terms
arising from the physical contact expansion.

## 3. Construct a single frame that respects all the tests

Suppose now $H_{J_*}$ is empty.
For (1) take $\nu=1/2$ and $t=b/2048$.
For (2) take $\nu=(1+(M+1)\Gamma^2)^{-1/2}$
and $t=b\nu^4/128$. In either case work with the
tensor $W^\circ$ of Transfer §1 on $V_t$.
For a core or group $C$ in the respective proofs of
[Recovery](recovery.md) or Variants §3 take its
containing ball $B$ and, in case (2), the actual
union $A$ there. Form the orthogonal sum
$$
      U_C=\bigoplus_{i=0}^{J_*-1}
                   \mathbf1_{C\cap(H_i\setminus H_{i+1})}V_t .
$$
It contains the restriction of $V_t$ and has plus
complex dimension at most $J_*(R+k)$. The projection
to every initial set $C_j=C\setminus H_j$ preserves
$U_C$.

In $C_j$ take the leading $2j-1$ chiral quaternion
left singular directions in (1), or the lines of
(2), first on $B_j$. Restrict to $C_j$, project
to $U_C$ there and take the span $D_j$. Its dimension
is at most $2j-1$. On $U_C$ use the contraction $T_j$
which acts by orthogonal projection onto $D_j$ on
$C_j$, identity off $C_j$. Best approximation on
the initial set gives, for $v\in V_t$,
$$
     \|(1-T_j)\mathbf1_C v\|\le
       \begin{cases}
          \sqrt\delta\,\|v\|/J_* &\text{in (1)},\\
          \Gamma\|\mathbf1_{A^c}v\| &\text{in (2)} .
       \end{cases}
$$
In fact an approximant on the larger set remains an
approximant after the two contractions, since the
restricted original already lies in $U_C$.

Apply the projections in **decreasing** order of $j$
and let
$$
             D_C=\operatorname{ran}(T_1 T_2\cdots T_{J_*}).
$$
A telescoping sum with contractions on the left gives
$$
    \|(1-\Pi_{D_C})\mathbf1_C v\|\le
       \begin{cases}
          \sqrt\delta\,\|v\| &\text{in (1)},\\
          J_*\Gamma\|\mathbf1_{A^c}v\| &\text{in (2)} .
       \end{cases}                                                 \tag{4}
$$
At stage $j$ the restriction of the current range to
$C_j$ has dimension at most $2j-1$. All subsequent
maps on smaller sets act internally on $C_j$ and
leave its exterior alone. Hence
$$
       \dim_{\mathbb H}\mathbf1_{C_j}D_C\le 2j-1
                         \qquad(1\le j\le J_*).                    \tag{5}
$$
This is the reason for the order. All operations
split by chirality and respect the partner. Choose
a single chiral paired basis of $D_C$ adapted to
the **nested kernels** of its restrictions to $C_j$,
by orthogonal differences. At most $2j-1$ basis
lines can meet $C_j$. The others are supported
entirely in $H_j$. Designate all these basis
lines of $D_C$ and complete the frame on $U_C$.

Allow a single visit anywhere in that frame.
On any repeated visit require every coordinate in
that cell to be a member of a designated line.
Repeats of a complex coordinate give zero by
alternation. Use (4) in the ordered-pair loss of
Recovery §3, or in Variants (4) with $J_*\Gamma$
in place of $\Gamma$. The retained norm is exactly
of the new type up to vanishing repetitions. The
second proof uses the full group spaces on the
right of the recursion and can choose the frame
anew at each stage, just as before.

## 4. A common bound for all restricted words

Use the original lists, including any additional
separated positions, as in Packets. Within each
cell group the two members of **the same** line,
when both occur, as a single degree-two label.
Use each remaining member as a single label.
Bound the sum over member choices by Packets (3).
On each positive side a cell visited $k'$ times
on that side now supplies $k'$ **distinct lines**.
For $k'\ge2$ they all lie in $D_C$. With
$j=\lfloor k'/2\rfloor$ and (5), at least
one of the lines lies entirely in $H_j$, since
$2j-1<k'$. Here $k'\le r_*$.

Fix a cell assignment, a pattern of single and
double labels and, in repeated cells, the indices
of the designated lines in use. There are at most
$C_*$ choices in total because the cell count is
at most $J_1$ or $J_2$, each at most $C_*$, and
$r_*$ is fixed. A single unrestricted frame index
in a cell visited once can be summed by completion
as in Packets §2. For a required witness line in a
repeated cell, complete it in the physical **subspace
on $C\cap H_j$**. For all other fixed lines complete
on their cell. Each replacement holds with all the
other rows fixed by positivity and invariance of the
sum over a full paired basis. It is unnecessary to
enforce distinctness after this enlargement. The
additional positions each form their own singleton
block. On enlarging to independent sums, a side with
any repeated cell has exactly the bound of Collision
(1), on the same draw. In particular the witness has
become an actual summed mass label on that side, even
when the frames depend on all links. The adaptive
choice of sets or lines creates no additional sum
over gauge-dependent frames.

For clarity, define $\widehat B_I$ on the entire
sample space as $B_I$ of Packets plus $C_I$ of
Collision summed over all partitions with a repeated
block and all sizes through $M$. Use a common
deterministic lower bound on the separations
with reciprocal at most $C_*$, decreasing the bound
for all terms if necessary. Set
$$
     \widehat A_\varnothing=\widehat B_\varnothing,\qquad
     \widehat A_f=(\widehat B_f\widehat B_\varnothing)^{1/2}.
$$
The preceding argument, including the old separation
bound for a side without a repeated cell, bounds the
original restricted norm by $C_*\widehat A_I$,
**uniformly over all choices**. Moreover
$$
       [\widehat A_\varnothing]\le C_*,
           \qquad [\widehat A_f]\le C_* L^{-u/8}.                  \tag{6}
$$
Indeed Collision (1) costs less than $L^{-u/4}$
after any fixed number of the allowed factors for
large $N$. The integral Cauchy–Schwarz step again
uses the original one-division measure.

## 5. Large rank and transfer

For the whole ball use the last test $j=J_*$.
Discard at most $2r_*$ complex directions per ball.
In case (1), the remaining squared local norm costs
at most $\delta\|v\|^2$. In (2), use the stated
exterior loss on the full ball. As in Setting §3 and
Variants §2 we obtain the broad minus condition with
$\ell=2r_*(M+1)$ and the corresponding $\nu$ of §3.
After the old-ball deletions the positive plus trace
is at least $\nu^2(R-\ell)$ by the same subspace
argument. In particular, when
$$
             \nu^2 R\ge128 J_0(2M+2+\ell),
$$
the common and box-dependent trims in
[Extension](extension.md) retain at least
$\nu^2 R/64$ in the chosen interiors.
Use the gain $\nu^4 D\sqrt R/32$ of Variants §2
in both cases, compatible with $t=b\nu^4/128$.
All old lists still obey the spatial deletion rule
and the new positions are separated singletons.
Deleting any ordinary coordinates from a list
leaves an allowed list. The omitted Hilbert–Schmidt
price in Transfer (1) increases by at most a factor
$\sqrt{J_*}$ on using the enlarged frame spaces
(with $J_2$ in the group proof). Therefore Transfer
§1 with the gain just proved still costs at most
$C_*$. Below this rank threshold absorb the rank
directly. By (6) and §2 we obtain Setting (4), then
all the stated conclusions by Transfer §§2–4.

## 6. Reducing the number of tests

For a bound $R\le C_*$ on the inner window, use just
$j\le\lfloor M/2\rfloor$. In §3 split off a last layer
$H_{\lfloor M/2\rfloor}$ of unrestricted dimension,
leave it untouched by all $T_j$ and use its full
local frame. The adapted basis then has the property
required for every $k'\le M$. In §4, for a repeated
cell take a fixed pattern of distinct line labels,
their equality between the two members in a double
label, and their support tags in the filtration.
These are finitely many choices independent of the
number of lines. Sum the actual indices independently
on both sides, allowing repetitions after enlargement.
For a tag the corresponding frame is orthonormal and
supported on the tag's set, so its sum is dominated
by completion there. This is the injection argument
of Packets §2 applied to the distinct labels, including
arbitrarily many possible indices on the last layer.
There is no factor for a line absent on both sides.
The plus frame dimension bound uses the new number
of layers. This proof works without removing any
event. At unbounded rank the same version applies
if one supplies separately the broad and surviving
trace estimates of §5 with $\ell,\nu^{-1}\le C_*$.
