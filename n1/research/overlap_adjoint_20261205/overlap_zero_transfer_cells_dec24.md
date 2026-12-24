# Descent at every width in the massless and saturated laws

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the laws (1)–(4)](overlap_zero_transfer_laws_dec24.md),
[windows (1)–(4)](overlap_zero_transfer_windows_dec24.md)
and [the probe (1)–(2)](overlap_zero_transfer_probe_dec24.md)
through **a72fbdb65473200a398a0b13edab91378d1d343e**.
Here $P$ is gauge and translation invariant, including
$\mathbb P_0$ and each $\mathbb P^{(k)}$ of laws (2).
Keep $t\in[e^{-B\beta},2e^{-b_0\beta}]$ independent of $P$.
The test includes the complete kernel at weight one.

For a ternary width $n\le N/32$ use the [descending
columns §2](overlap_thermal_probe_target_dec24.md)
of the [actual kernels](uv20_exact_blocking.md).
On the cell of corner $X$, $v_{n,X}(x)=n^{-2}R_x^T f(x)$,
zero off it. The deterministic site vectors have norm
at most one in the twelve spin-color slots. The signed
adjoint transport $R_x$ runs back to $X$ along the
coordinate runs in successive descending ternary places.
Take one such array for each distinct pair of width and
root, with arbitrary deterministic weights satisfying
$$
 v=\sum_{\substack{n,X\\\mathrm{widths,\ roots}}}
            w_{n,X}v_{n,X},\qquad
 \sum_{\substack{n,X\\\mathrm{widths,\ roots}}}|w_{n,X}|^2\le1 .
$$
Uniformly in all these data and all $i\ge j$,
$$
 \boxed{\begin{aligned}
 \mathbb E_P\langle v_{n,X},B_t v_{n,X}\rangle
                        &\le C\ell\beta^{-\epsilon/8},\\
 \mathbb E_P\langle v,B_t v\rangle
                        &\le C\ell^2\beta^{-\epsilon/8},\\
 (\mathbb E_P\|v\|^p)^{1/p}&\le C\sqrt p\quad(2\le p<\infty).
 \end{aligned}}                                                     \tag{1}
$$
Use counting norm. This permits conjugate columns and any
fixed unitary spin action. The choices are before integration.

## 1. Centering on the translated list

Take $\beta^{10000}\le n\le\min(N/32,e^{2B\beta})$ and
a list of $m'$ distinct origins $\tau$ with such columns
$v_\tau$ at width $n$. For any **common** random orthogonal projection
$\mathcal P$ with $\mathbb E_P\operatorname{rank}\mathcal P/m'
\le C_0\beta^4/n$,
$$
 \frac1{m'}\sum_{\substack{\tau\\\mathrm{origins}}}
        \mathbb E_P\|\mathcal P v_\tau\|^2
   \le C H_n,\qquad
 H_n=\ell^{30}\left(\frac{\delta}{1+\log n}+\eta+\beta^{-8}\right),
 \quad \delta=\beta^{-1/2},\quad\eta=\beta^{-6/5}.                  \tag{2}
$$
In [translated columns (1)–(3)](overlap_thermal_probe_translates_dec24.md),
blob **0b1027126c28a4f78e83d1fd57e7878b3be4eede**,
use the largest $k'$ with $3^{k'}L\le n^{1/16}$.
Thus $c(1+\log n)\le k'+1\le C_B\beta$ and the spans
fit within $S/64$. They include **all** intervening links.
Use (4) of windows in place of the binary length sum.
For a fixed axis $\mu$ and other direction $\nu$, use
a transverse excluded band $[s',s'+h)$ modulo $9h$,
$h=3q\,27^l$, at a ternary residue width
$n^{1/8}/3\le q\le n^{7/8}$, $0\le l<\lceil60\log\beta\rceil$.
Here $h\le C q\beta^{205}$, $9h\mid n$ and $n^{1/16}<h/9$.

On each parity order the pairs (copy, line) with excluded
lines first, uniformly within both lists. The average
squared conditional mean of the selected adjoint rotations
summed over heights costs $C(\delta+(k'+1)\eta)$ by windows
(4), counting zero on excluded lines. Average over both
parities. Translation between copies and transverse
translation of the phase make this average the same at
each copy and independent of $s'$. Choose a single height
costing $C(\delta/(1+\log n)+\eta)$ on average. At every
specified line the same bound holds averaged over a
uniform phase and orders by translation. For phase atoms
at most $3/h$, multiply by at most $27$. A shift of the
node in the axial direction costs nothing.

When $M=1$ use the common order and classes of translated
columns §§2–3. For $M>1$ the origins may span a full
period, while the bound on a given copy uses no conditioning
on its other copies. The following localization avoids
exposing them. Partition origins on axis $\mu$ into strips
of $n$ successive starts. Use even and odd strip numbers
as an additional binary class, valid since $N/n$ is even.
Origins in distinct strips of one parity have disjoint
cell supports. For one strip use a common lift enlarged
on the right by $n$ and at both ends by $2h$. All the paths
and all the block positions needed on this strip are in
an axial span at most $3n<S/4$ for large $\beta$.
Use only links in this span for conditioning. In each
of the original classes fix the phase and reveal successively
the selected free lists at the prescribed axial positions
in increasing order, with a uniform order of both parities
together at each position. All other links of this span
are given initially. Before a specified reveal, enlarge
the conditioning to the full exterior of its replicated
node on that parity and preceding pairs of an excluded-first
order there. This contains every fixed link of the span
and every earlier reveal. In fact other positions are
disjoint, and no other copy at the given position meets
the span. Couple the order by restricting an independent
uniform ordering within the selected class to the relevant
copy and parity. Independent orders and unrevealed priority
labels convey no gauge information. Conditional Jensen
therefore gives the stated line bound here too. Orders
can be taken separately across disjoint strips.

Now the last selected rotation is centered in the common
order as in translated columns §§3–4. The tests of the
three digits at $3h,h,h/3$ discard squared norm at most
$(23/27)^{\lceil60\log\beta\rceil}\le\beta^{-8}$.
Each retained path meets the chosen product once at its
last selected position. All other selected factors on that
path occur earlier, since the product fits in the last
part of a step of length $h$ and misses its first third.
The squared centering error in mean is at most
$C(\delta/(1+\log n)+\eta)$. Between origins differing
modulo $q$ transversely, the centered inner product has
second moment at most $C(h/n)^4$ within each class.
Indeed outside distance $9h$ the four last occurrences
in its square are distinct, and the latest one has zero
conditional mean. The count of nearby site pairs is at
most $C n^4 h^4$. Across distinct strips in a single
strip parity the entry is identically zero. Only a bounded
class refinement has been used here, independently of $M$.

Apply [the partition argument (1)–(3)](overlap_thermal_probe_rank_dec24.md),
blob **5bc2f8a16fe0170861ea948de47355dc8b5e6327**,
on the entire list. The partitioned Gram matrices use a
single rank even across strips, without paying a rank
allowance per strip. Each of the fourteen transverse
refinements through residue $n^{7/8}$ costs $C\ell^2$
and the above squared errors, with the same off-block price
$C\beta^{412}n^{-1/4}$ and final $C\beta^4 n^{-1/2}$,
both bounded by $C\beta^{-8}$. This gives (2).

## 2. Summing over siblings

Let $u$ be the least ternary width at least
$\beta^{1+\epsilon/4}$. At width at most $u$ use the
compressed trace of laws (3), giving
$C u^4\beta^{-4-2\epsilon}\le C'\beta^{-\epsilon}$.
In a larger cell keep its width-$u$ subcell diagonals,
then add all ordered siblings at widths $n=u,3u,\ldots$
through one third of the cell width. A parent can be
tested at its **own** corner even for the expectation
of a cross term. For fixed two sites and spin indices
the color block with transports to the parent corner
transforms by conjugation there. Its expectation is scalar
in color by gauge invariance. With both transports extended
to the original corner the expectation is scalar there too.
The two color traces coincide fieldwise by the common
orthogonal transport and cancellation of the common spin
sign. Thus the expectations agree entrywise before
contracting the deterministic data. This argument does
not take an absolute value inside the expectation.

For $u\le n<\beta^{10000}$ use the [last $L$ layers
deletion](overlap_thermal_probe_levels_dec24.md) at a
digit distinguishing the two children. The larger-digit
child traverses the specified line once and the remaining
part of the other misses it. Apply probe (2) with
$q\le C\ell$ since at most $1+\log_3 L$ small places
and a bounded number of longer disjoint runs can meet
this axial window. With $M>1$ the parent width $3n<S/4$
excludes all other copies. The norm price of deletion
is $C\sqrt{L/n}$. At each level in a cell of width $b'$
there are $81\cdot80(b'/(3n))^4$ ordered pairs and the
two norm factors give $(n/b')^4$. Thus these levels cost
at most $C(\sqrt{L/u}+\ell^2\sqrt\delta)$ in total.

For $\beta^{10000}\le n\le e^{2B\beta}$ take
$l'=\lfloor n/\beta^4\rfloor$. Delete the last $4l'$
layers on the left child in the separating axis. Use
the $l'$ axial and all transverse translations of
[all cells §2](overlap_joint_cells_dec24.md). The two
common buffers at $-2l'$ relative to the split and at
$N/2$ have length $d<l'$. Probe (1) with one interval
gives range and domain projections of expected rank
divided by $N^3 l'$ at most $C\eta'/l'\le C'\beta^4/n$.
Apply (2) to both lists, using the norm bound two on
the retained block. For each parent-to-child transport first expand in
the nine color matrix units, with scalar coefficients of
modulus at most one. Take absolute values on the resulting
own-corner entries before applying the projection bound
with deterministic profiles. Signed translation back gives
the sibling price $C(\beta^{-2}+H_n+e^{-C_3\beta})$.
These levels cost at most
$$
 C[\beta^{-1}+\ell^{30}(\delta\ell+\beta\eta+\beta^{-7})].
$$
Above $e^{2B\beta}$ use [all cells §3](overlap_joint_cells_dec24.md).
Its exponential bound on $B_t$ follows from the two
resolvents of $A$ at $\pm\mathrm i t$ and is fieldwise.
Deleting $\lceil\sqrt{n/t}\rceil$ layers costs a total
at most $C_B e^{-B\beta/4}$ including the residual cross
blocks. This proves the first line of (1).

## 3. Different widths and roots

Use [the common-root estimate §§1–3](overlap_joint_roots_dec24.md),
blob **02da315a26f728eb4f15e10f4606a220dd4fd56d**,
with $B_t$ itself. Distinct root terms vanish by independent
site rotations, including when one root lies on the other
path. For one root, positive Cauchy–Schwarz and the first
line of (1) pay for the larger width $b'\le\beta^{50000}$
or $b'/n\le16\beta^4$, at most $C\ell$ such terms in
each row or column. Otherwise for $b'\le e^{2B\beta}$
the two-width separation there uses probe (1) and (2)
above on the same $N^3\lfloor b'/\beta^4\rfloor$ translates.
Its price is $C(\beta^{-8}+\sqrt{H_n H_{b'}})$, using
the deterministic support bound $n^4$ on the small-column
frame when $n<\beta^{10000}$. The rank-one majorant
has norm at most
$C\ell^{30}(\delta\ell+\beta\eta+\beta^{-7})$ by summing
$H_n$. Above $e^{2B\beta}$ the fieldwise estimate (3)
of common roots gives Schur sums bounded by
$C(\beta^{-8}+\beta e^{-B\beta})$. This proves the second
line of (1). For the third line the squared norm bound
for each independent root rotation is $5/4$ times that
root's squared weight sum by geometric overlap. The
bounded-differences proof in common roots §3 therefore
applies unchanged.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
