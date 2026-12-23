# A summed time pair in the presence of the other Wilson pairs

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
C14 and C18 at D01–D04 and E10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December UTC.
Keep the [joint sequence](wilson_magnetic_cells_target_dec23.md)
and [blocks (1)–(5)](wilson_magnetic_blocks_dec23.md).

## 1. Products with all time positions still summed

At a spatial site $\mathbf y=(x,y,z)$ take true time
intervals $[u,u+d)$ with $u\in d\mathbb Z$. Use the
vertical line at that site. Write $Q(\varphi;p,q)$
for (4) of blocks with $s=d$, coefficient
$\varphi(u/b,\mathbf y/b)$, supported in a fixed compact
box in these units. The scalar $\varphi$ may be complex.
First use products of a bounded spatial weight and a
smooth compactly supported time weight. For each such
factor put
$$
 \mu(\varphi;p,q)=\frac{d}{b^4}
       \sum_{\mathbf y,u\ {\rm sites,\ interval\ starts}}
          \varphi(u/b,\mathbf y/b)
          \sum_{n\in\mathbb Z\ {\rm lags}}P^{\rm cl}_{p,q}(n,0).
$$
We prove, for every fixed number $r$ of such factors,
$$
 \boxed{\displaystyle
           \left\langle\prod_{i=1}^r Q_i\right\rangle
                     -\prod_{i=1}^r \mu_i\longrightarrow0 .}       \tag{1}
$$
Here $i$ enumerates the pair labels. All six clover
orientations are permitted together. The fields have
the common physical signed vacuum, including when their
ordered times interlace. The inner sum in $\mu$ is
the integral of [mixed (5)](wilson_magnetic_mixed_dec23.md)
at zero displacement. In particular there is no
additional factor of three. We always sum over positions
before taking norms of the spectator field.

## 2. A long neutral gap

For the moment put the time supports in disjoint ordered
windows of fixed positive separation in units of $b$.
Let the first window have width at most one tenth of
its separation from the remaining ones. We can also
require all windows to have the same width and successive
gaps at least ten widths. Let $W$ be the product of all
factors except the first, with its actual position sums.
Use the weighted columns of [intervals §1](wilson_electric_intervals_dec23.md)
now in **true time**. Take $V_W$ to be the column of $W$
read from its far exterior toward an earlier fixed cut
$T_0$ between the first and second windows, at distance
at least a constant times $b$ from each. In this proof
$W$ denotes a word, independent of the lift notation of
blocks. Its interval has fixed ends for every choice of
positions, with the ordinary unmarked transfers filling
the differences and a neutral input and output. With
no spectators use the identity column and a later cut.

For precision the following are the changes in the
parameters of intervals §1. Total time lengths now obey
$l\le C b=O(N^{5/6})$ in (1) there, with
$\xi=N^{-11/12}$ and $\eta=N^{-1/8}$. The proof there
uses $N-2l$ for the large-ratio moment and
$(1+\xi)^{Cb}\le2$ eventually. Hence the tail at
$r'>1+\xi$ costs $\mathfrak e_N$, an error smaller than
every inverse power of $N$, since $N\xi=N^{1/12}$.
Here $r'$ denotes the ratio of transfer eigenvalues.
The one-adjoint cutoff $r'\le1-\kappa h$, $h=1/\beta$,
still has the same negligible complement. The restriction
to the polynomial set of reachable sites on cylinders
is as in [the cylinder §1](wilson_electric_cylinder_dec23.md).
All sums of columns here have polynomial length and
polynomial coefficient costs in the sense of intervals (1).
Indeed at fixed positions expand each clover into its
bounded link factors with cost $C\sqrt\beta$, and use
temporal gauge, keeping one neutral exterior projection.
There are a fixed number of clovers. Changes of the
charged sector, or endpoints at different sites in
different terms, require only polynomially many possible
sites. Each scalar pair has neutral exterior. The
smooth filters of intervals §1 preserve the column bound
with these parameters. In (3) there still $\xi\le h$,
$\eta/h\to0$ and the norm errors from the tail absorb
all polynomial counts.

Reflection in the cut gives
$$
                        \|V_W\|_w\le C_r .                          \tag{2}
$$
Indeed its square reads $W$ and an independently summed
reflected conjugate in a single trace with neutral
exterior, as in [tail (2)](wilson_electric_tail_dec22.md).
Choose the cut away from both marked supports. The
reflection reverses the vertical transports and changes
the sign of each electric clover. The reflected grid may
be translated and is allowed by blocks (5), which bounds
this square. No positivity of the full gauge history
is assumed.

Write $\mathcal R_0$ for neutral propagation on columns.
For $g_0\ge c b$, $g_0\le Cb$ and $|v|\le C' d$ integral,
$$
 \begin{aligned}
 \|\mathcal R_0^{g_0} V_W\|_w&\le 2\|V_W\|_w+\mathfrak e_N,\\
 \|(\mathcal R_0^{g_0+v}-\mathcal R_0^{g_0})V_W\|_w
        &\le C''d b^{-1}\|V_W\|_w+\mathfrak e_N.                    \tag{3}
 \end{aligned}
$$
On $0\le r'\le1$ use
$(1-r')r'^{g_0-|v|}\le1/(g_0-|v|+1)$ per changed step.
On $1<r'\le1+\xi$ use $2\xi$ per change and above that
use the tail. Also, up to negligible norm, the first
column is on $1-2\eta\le r'\le1+2\xi$, using the smooth
neutral filter of intervals (2).

## 3. The second side of the time sum

Let $u$ run over starts in the first window and put
$V_u=\mathcal R_0^{T_0-u}V_W$. Include all spatial sites
in a fixed box $|\mathbf y|_\infty\le C b$. With plane
$p$ let $M$ be its end operation applied to a neutral
column, pointing toward an adjoint gap at $\mathbf y$.
For magnetic $p$ it is the three-component multiplication
$F_p(\mathbf y)/g$ at zero time width. For electric $p$
it is the endpoint of [electric time §2](wilson_electric_time_dec22.md)
with fixed padding, either orientation, with no spatial
offset. Use $\mathcal R_{\mathbf y}$ for ratio propagation
with that one adjoint. We require
$$
 \boxed{\displaystyle
 \frac{d}{b^4}\sum_{\mathbf y,u\ {\rm sites,\ starts}}
   \sum_{\substack{0\le k<d\\{\rm nonnegative\ gaps}}}
       (1-k/d)\,
       \langle M V_u,\mathcal R_{\mathbf y}^k M V_u\rangle_w
                                    \le C_r .}                      \tag{4}
$$
Every term is nonnegative. For an electric plane use the
last line of intervals (6) with the band reduction of
(3). The proof there works through $d$ rather than
$\lceil\beta^3\rceil$, by the same geometric series on
the retained ratios. The upper part remains negligible
after $d=N^{o(1)}$ terms. Alternatively the terms beyond
$A_N$ have total $O(\beta d e^{-c A_N/\beta})$ by the
gap and the crude endpoint norm. This proves (4) in
that case.

For a magnetic plane the proof is different. Restore
the two positions $u+i,u+j'$ inside each interval:
$$
 \sum_{0\le k<d\ {\rm gaps}}(1-k/d) r'^k
       =\frac1d\sum_{\substack{0\le i\le j'<d\\{\rm positions}}}
                                                   r'^{j'-i}.
$$
For these terms change the two powers $T_0-u$ in $V_u$
to
$$
              T_0-u-j',\qquad T_0-u+i-d+1                         \tag{5}
$$
respectively on the later and earlier side. The total
error in (4) is $O(\beta d^2/b)+\mathfrak e_N$ by (2)–(3),
the operator norm $C\sqrt\beta$ of the multiplication,
and the bounded propagation on the stated columns.
Indeed the triangular weights sum to $(d+1)/2$.
The new reading is exactly $W$ on its original positions,
the two magnetic markers, and the reflected conjugate
of $W$ in the plane of time $u+(d-1)/2$. To check this,
the reflected cut is at $2u+d-1-T_0$. Its distance to
$u+i$ is the second number in (5), and the distance
of $u+j'$ to $T_0$ is the first. The exterior neutral
power is always whatever remains of $N$ after these
intervals, by the right inverse powers in the column
pairing. No weight of a second vacuum has been used.

The triangular sum is now half the full square plus
half the diagonal sum. The first term is a factor (4)
of blocks with $s=d$ and the second is one with $s=1$:
the latter has prefactor $(d/b^4)/d=1/b^4$.
There is an overall factor three because (4) here uses
the dot rather than the dot divided by three. Reversing
the positions within a magnetic square preserves the
dot, including its relative line.

The reflected word so far depends on $u$. For every
spectator start $v$ its reflected **start** is
$v'=2u-v$, since both intervals have length $d$. Its
weight in the reflected copy becomes the conjugate of
the original weight evaluated at $(2u-v')/b$ in the
time argument. Allow $v'$ to range over the fixed
enlarged reflected box of starts in $d\mathbb Z$.
No dependence on $u$ remains in this range. The window
separations ensure the reflected labels are always
strictly earlier than the first window on these enlarged
boxes. The new root at the earlier end of a reflected
interval gives the same scalar since the common line
cancels. Periodize the time weight on a larger fixed
box with a margin, so that the periodization equals
the original function on all the required differences.
Its absolutely summable Fourier series separates
$e^{2\mathrm i\omega u/b}$ and $e^{-\mathrm i\omega v'/b}$
for each frequency $\omega$, with a bounded sum of
absolute coefficients by two integrations by parts.
Thus each Fourier product is covered by blocks (5),
with independent positions in the original and reflected
words and with all remaining phase factors on the
central pair. The diagonal part uses the same start
phase at every individual site of the corresponding
interval. The number of weights is fixed. This proves
(4). Estimating the norm of one unsummed magnetic point
instead would have lost a factor of order $d$.

## 4. Replace the first pair

For an ordered pair of different times in the first
factor use the earlier clover as the endpoint on the
identity column. The later clover faces it from the side
of $W$. For padded widths $2l_1,2l_2$ take $l_i=0$
on a magnetic endpoint and the fixed half-width on an
electric endpoint. If the time difference is $n$ larger
than a fixed $K>2(l_1+l_2)+1$, the exact time trace
is a pairing with intervening power
$k=n-l_1-l_2$ of $\mathcal R_{\mathbf y}$ as in electric
time (4). The two columns are $M_1 1$ and
$M_2\mathcal R_0^{T_0-u-j'-l_2}V_W$, with the actual
reversal signs in the endpoints. Here the later time
is $u+j'$. Use (3) to replace the second neutral input
by $V_u$. Each fixed endpoint operation costs
$C\sqrt\beta$ on these columns plus negligible error,
by the bounded-width expansion and intervals (2).
After the $1/d$ inside the product of the two $X$'s,
summing this error costs $O(\beta d^2/b)+\mathfrak e_N$.

Apply Cauchy–Schwarz using half the intervening power
on each end and the counting weights $d/b^4$ and
$1-n/d$ for the sites, starts and positive lags.
Use absolute values of the bounded tests. Since
$1-n/d\le1-k/d$, the squared bound on the spectator
side is (4). On the identity side the bound is
$$
 C\sum_{\substack{K-l_1-l_2\le k<d\\{\rm gaps}}}
        \langle M_1 1,\mathcal R_{\mathbf y}^k M_1 1\rangle_w .
$$
Its cutoff upper limit tends to zero with $K$ by
[mixed §2](wilson_magnetic_mixed_dec23.md), including
the asserted restricted inverse-energy tails there.
Indeed the series below ratio $1-\delta$ has geometric
decay in $K$ and the remaining retained part is bounded
by that restricted tail, while the upper-ratio errors
were discarded in each moment. This works with either
orientation and both plane types.

For any fixed signed lag $|n|\le K$ read the two marks
together on a bounded interval. Subtract their free
scalar $P^{\rm cl}_{p,q}(n,0)$ times the ordinary
unmarked interval, with the lag sign in the same order
as the labels. This centered column on $1$ has norm
tending to zero after propagation through a neutral gap
of length at least $c b$. In fact its squared norm
after any fixed additional length is a reflected
two-end reading. By the joint patch limit of
[patches §§2–4](wilson_electric_patches_dec23.md)
and the fixed pattern proof of intervals (8), the
limit tends to zero as that length grows. The separate
Wick means vanish by centering and every remaining term
contains a decaying cross contraction. At ratios at
most one a longer gap only reduces the squared norm,
and at ratios above one up to $1+\xi$ the further power
costs at most two for large $N$. The rest costs
$\mathfrak e_N$. All translates have the same estimate.
Thus pairing against (2) gives a vanishing error at
each fixed lag, including all coincident leaves.
Explicitly there are $O(b^4/d)$ choices of spatial site
and interval start. The normalized sum over the earlier
position at fixed lag costs at most one inside each
interval. Thus the triangle inequality costs at most
$(d/b^4)O(b^4/d)$ times the **uniform** local norm
error. No rate for that error is needed.
The scalar factor leaves just $\langle W\rangle$ by
the exact neutral propagation. Take the cutoff first
and then $K$ to infinity. By absolute summability of
the mixed pair limit the triangular weights give
precisely $\mu_1$. This replaces the first pair with
$o(1)$ error in the full integrated product. Iterating
proves (1) for the separated windows.

## 5. Remove the windows

Partition each fixed time support by a smooth partition
of unity into $O(1/\epsilon)$ windows of width at most
$\epsilon$ and bounded overlap, using translates on
a grid of spacing $\epsilon/2$. For each fixed
$\epsilon>0$ and all sufficiently large $N$, a product
of $r$ such localized factors has absolute reading at
most
$$
                    C_r\epsilon^r+o(1).                            \tag{6}
$$
Indeed use blocks (1) with $J=\epsilon b^3/d\ge N^2$
in each factor since $b^3/(dN^2)\to\infty$. Its number
of intervals at fixed $x$ is at most $C\epsilon b^3/d$.
The normalization supplies an extra $\epsilon$ per
factor. The cost of close layers in blocks §3 still
tends to zero at fixed $\epsilon$. The constants in
the first term use the suprema of the original tests
and are independent of $\epsilon$. The same bound for
the scalars uses just counting and absolute lag summability.
Windows with a pair closer than ten widths number
$O_r(\epsilon^{1-r})$ by first choosing the other
$r-1$ translates. Their total upper limit thus costs
$C_r\epsilon$. Apply the separated proof to the rest
at fixed $\epsilon$ and then decrease $\epsilon$ to
zero. This proves (1). The argument uses the growing
number of **transverse** intervals in (2) of the target.
No unproved uniform bound on an arbitrary neutral
magnetic column is needed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
