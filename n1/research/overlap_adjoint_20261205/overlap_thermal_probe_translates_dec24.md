# Centered columns for all translates of a descending cell

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the original tree (1)](overlap_thermal_probe_target_dec24.md)
and [the binary lengths (1)](overlap_thermal_probe_chain_dec24.md)
at **761d155d02454b0fa6d9683c0f4e61cecb07ebff**.
Keep their $m,\beta,N,\ell,d,L,\delta,\eta$. Fix a ternary side
$\beta^{10000}\le n\le N/32$. This lower bound is only used
to fit the scale choices below. Take any set of distinct origins
$\tau$ on the torus and a column $v_\tau$ in the cell of side
$n$ at each origin. It has the original descending path and
arbitrary deterministic data of norm at most $n^{-2}$ at
each site, zero outside the cell. The data can differ between
origins. Use the counting inner product and the given thermal signs.
All columns are evaluated on **one common original field**.

## 1. A short sequence of powers of three

Fix a direction $\mu$ and any one other direction $\nu$.
Let $q$ be a power of three with $n^{1/8}/3\le q\le n^{7/8}$.
At each of
$$
        J=\lceil60\log\beta\rceil,\qquad
        h=3q\,27^r,\qquad 0\le r<J
$$
test the following three ternary digits of the site offset
from its own origin:
* the digit at $3h$ in direction $\nu$ is nonzero,
* the digit at $h$ in direction $\mu$ is nonzero,
* the digit at $h/3$ in direction $\mu$ is zero.

Use the first successful test. Write $v_{\tau,r}$ for
$v_\tau$ on those sites, zero elsewhere, and $v_{\tau,*}$
for the remaining column. All these tests fit, since
$h\le C q\beta^{205}$ and $9h\le n$. They are on disjoint
digits, each successful with site fraction $4/27$.
Consequently
$$
 \|v_{\tau,*}\|^2\le (23/27)^J\le\beta^{-8}.                         \tag{1}
$$

For fixed $r$, divide the origins into at most $2\cdot9\cdot27$
classes, specified below. On each class there are columns
$w_\tau$ of the same support as $v_{\tau,r}$, allowing
additional zeros, using the original probability and an
independent choice of an offset and orders. They satisfy
$$
 \boxed{\begin{aligned}
 \mathbb E\|v_{\tau,r}-w_\tau\|^2
 &\le C\left(\frac{\delta}{1+\log n}+\eta\right),\\
 \mathbb E|\langle w_\tau,w_{\tau'}\rangle|^2
 &\le C(h/n)^4
 \quad\text{if }\tau-\tau'\text{ is nonzero modulo }q
                 \text{ in some direction other than }\mu .
 \end{aligned}}                                                       \tag{2}
$$
The bound on the second line is internal to one class.
It permits overlapping cells. The same ordering and centering
are used for every column of the class. We prove (2) before
introducing any projection against which these columns are tested.

## 2. A common choice of a product length

Let $k$ be largest with $16d\,2^k\le n^{1/16}$. Then
$k+1\ge c(1+\log n)$. At each transverse position $i$ a
block at a height between zero and $k$ will use the
fundamental product in binary lengths §1, including the
intervening bonds. The span has at most $n^{1/16}<h/9$
bond starts. Write $R_i$ for its adjoint rotation.
The following choice leaves some transverse lines fixed
throughout, including those used by earlier ternary places.

For a phase $s$ modulo $9h$ exclude the lines with
$i_\nu\in[s,s+h)$ modulo $9h$, selecting all other lines.
The period is divisible by $9h$. In binary lengths (1),
at one parity at a time, use no probes and put the excluded
lines first, then the selected lines, with independent
uniform orders within the two lists. At a node and line
use the squared Hilbert–Schmidt norm of the mean rotation
given its full exterior and earlier lines in this order.
Count zero for excluded lines. Average the cost in field
and orders, then over all $N^3$ lines of both parities.
The sum over heights is at most $C(\delta+(k+1)\eta)$,
since each of the nine entries is bounded by one with
zero Haar mean. Nodes at a given height agree by translation
in the axis. The average is also independent of $s$ by
transverse translation, which may exchange the parities.

Choose **one** height giving averaged cost at most
$C(\delta/(1+\log n)+\eta)$. At a prescribed line $i$
the cost averaged over a uniform phase $s$ equals this
same average, by translation of the phase and of the
orders. Consequently any random phase with point masses
at most $3/h$ costs at most $27$ times this bound on
each prescribed line, including the selection indicator.

Take any list of disjoint spans of this chosen height,
at ordered axial positions. Use the same phase throughout.
Free only the bonds in their windows on selected lines.
The connectors between windows remain fixed. Given the
other links reveal successively by position and within a
position in uniform random order of the selected lines
of both parities together. Use independent orders at the
different positions. One reveal gives the whole window
list on one line at that position. Write $M_i$ for the
mean of $R_i$ just before its reveal, conditioning also
on the phase and orders. For each position and line,
$$
 \mathbb E\left[\mathbf1_{\{i\ \mathrm{selected}\}}
                             \|M_i\|_{\rm HS}^2\right]
 \le C\left(\frac{\delta}{1+\log n}+\eta\right).                     \tag{3}
$$
Indeed enlarge the information to all links outside the
given position's windows on that parity, and all preceding
links in the excluded-first order on that parity. Its selected
order is the restriction of the joint order. The enlarged
information contains all earlier reveals and all fixed links.
The mean squared norm increases under the enlargement by
conditional Jensen. The independent orders elsewhere do
not change the enlarged prediction. Apply the preceding
phase estimate. Using a uniform order **without** first
giving the excluded lines would not justify this comparison.

## 3. One selected occurrence in each retained path

Use lifts of the origins in $[0,N)$ in every coordinate.
The class records the half period of $\tau_\mu$ and the
two intervals
$$
 \begin{aligned}
 \tau_\mu &\in [a,a+h/9)\pmod h,
                   &a&=0,h/9,\ldots,8h/9,\\
 \tau_\nu &\in [b,b+h/3)\pmod{9h},
                   &b&=0,h/3,\ldots,26h/3 .
 \end{aligned}
$$
Take $s=b-j$ with $j$ uniform on the integers $0\le j<h/3$.
The excluded band contains the whole second interval.
At axial coordinates
$$
                      a+l h+2h/3,\qquad l\in\mathbb Z ,
$$
place the starts of the blocks of §2. Use the positions on
the lift of the indicated half period enlarged on the right by
$n$ and by $h$ at both ends. This is shorter than one period
even including the span of the last block. Use increasing
order on that lift. Each full step of length $h$ starting at
$\tau_\mu$ modulo $h$ contains the block in its last half,
ending before the next step. No first third touches it.

Consider a retained site in test $r$. All earlier runs in
direction $\mu$ at places at least $9h$ use transverse
coordinate $\tau_\nu$ modulo $9h$, hence only excluded
lines. In the two places $3h,h$ at most eight full steps
of length $h$ occur in direction $\mu$. On the run at $h$,
the transverse coordinate in direction $\nu$ is shifted
from $\tau_\nu$ modulo $9h$ by an integer multiple of $h$
between $3h$ and $8h$. Indeed the nonzero digit at $3h$
has been completed, and the digit at $h$ in that direction
may or may not have been used. Every such shift lies outside
the excluded band for every allowed phase. The run in
direction $\mu$ at $h$ contains at least one step, and
all later places together advance by less than $h/3$ in
that direction. Other directions do not use any free bond.
Thus the **last** full step at $h$ uses one selected block
product once. Any other selected block used on this path
occurs at a strictly earlier axial position. The transverse
line and block position of the last occurrence are fixed
by the path, independently of the random phase.

Replace just that last occurrence of $R_i$ by $R_i-M_i$,
transposing both when required, and call the resulting
column $w_\tau$. All other factors are fixed links or earlier
reveals. Conditional on the phase, orders, fixed links
and reveals preceding the last occurrence, each such site
value has mean zero. Each has norm at most $2n^{-2}$.
The original and changed site values differ by at most
$n^{-2}\|M_i\|_{\rm HS}$. Summing the squared errors and
using (3) proves the first line of (2).

## 4. Pairs of origins

For $\tau,\tau'$ as in the second line of (2) no last
occurrence on one column has the same transverse line as
a last occurrence on the other. Indeed their transverse
positions are the respective origins modulo $h$ and $q\mid h$.
For a fixed origin all last occurrences of sites in a given
width-$9h$ cell are inside that cell. Therefore two sites
at torus maximum distance greater than $9h$ have distinct
last occurrences on that column.

Expand $|\langle w_\tau,w_{\tau'}\rangle|^2$ at two sites
$x,y$ in the intersection of the cells. At distance greater
than $9h$ the four last occurrences are distinct. In the
common order the latest one is centered and all other
three site values are measurable before it. Thus the
expectation of this term is zero, also for the conjugated
orders of the factors. There are at most $C n^4 h^4$
remaining pairs, each costing at most $16n^{-8}$. This
proves (2). No gauge independence between the cells,
or between different choices of $h$, was used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
