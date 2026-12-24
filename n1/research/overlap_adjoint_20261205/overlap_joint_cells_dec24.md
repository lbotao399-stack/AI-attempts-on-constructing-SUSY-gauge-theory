# Every descending resolution before the volume limit

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C18, C14.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [pressure (2)](overlap_joint_pressure_dec24.md),
[cuts (1)–(3)](overlap_joint_cut_dec24.md) and
[lines (1)–(5)](overlap_joint_lines_dec24.md)
through **134096073f827a4ebf8d59155cf1f6402ba5f3ec**.
Use their $L,d,\delta,\eta$, original thermal law,
$e^{-B\beta}\le m\le e^{-b_0\beta}$,
$t=m/\sqrt{1-m^2}$, $\epsilon=10^{-8}$, and $i\ge j$
without an upper bound.

At ternary lattice width $b'\le N/32$ let $\mathcal X_{b'}(t)$
be the maximum of $\mathbb E_m\langle v,B_t v\rangle$
over [single-cell columns](overlap_thermal_probe_target_dec24.md)
$v(x)=(b')^{-2}R_x^T f(x)$ on that cell, zero outside.
Here $R_x$ is the signed adjoint transport back to its
lower corner on the actual descending mean. The twelve-slot
arrays $f$ are deterministic with site norms at most one.
The maximum is after expectation. We obtain
$$
            \boxed{\displaystyle
       \sup_{\substack{1\le b'\le N/32\\\mathrm{ternary\ widths}}}
            \mathcal X_{b'}(t)\le C\ell\beta^{-\epsilon/8}.}         \tag{1}
$$
This includes cells of arbitrarily large physical width.

## 1. Below the first split

Let $u$ be the least power of three at least
$\beta^{1+\epsilon/4}$. For $b'\le u$ the reading is
bounded by the expected full positive trace on the cell.
Signed translations and pressure (2) give the upper bound
$$
     (b')^4 V^{-1}\mathbb E_m\operatorname{Tr} B_t
                 \le C u^4\beta^{-4-2\epsilon}\le C'\beta^{-\epsilon}.
$$
For $b'>u$ retain this estimate on each width-$u$ child
with its own corner transport. Indeed the upper transport
conjugates each color block at that corner and preserves
its color trace. In the original law, gauge invariance at
the output corner makes the expectation scalar in color
before or after that conjugation. Thus the two expectations
agree, including the sign cancellation at a changed lift.
The child weights $(u/b')^4$ add to one as in
[descent §3](overlap_thermal_probe_descent_dec24.md).

The rest is a sum over ordered siblings of width
$n=u,3u,\ldots,b'/3$. At each level there are
$81\cdot80(b'/(3n))^4$ ordered pairs and two norm
factors $(n/b')^2$ per pair. For $u\le n<\beta^{10000}$
use [the last-layer deletion](overlap_thermal_probe_levels_dec24.md)
in an axis where the child digits differ. Removing the
last $L$ layers on the smaller-digit child costs
$C\sqrt{L/n}$ in the level sum. The other paths contain
the same final $L$ bonds of the separating digit exactly
once. In the slab of these bonds the places below $L$ use
at most $1+\log_3 L$ axial runs. The longer runs have
disjoint axial spans and at most two meet the window,
up to a second list at a wrap. Apply lines (4) at
$q\le C\ell$ to the actual signed columns with every
ancestor. Summing gives
$$
             C\left(\sqrt{L/u}+\ell^2\sqrt\delta\right).            \tag{2}
$$
In particular no count of all the ancestors was inserted
in $q$. Eventually $u\ge4L$.

## 2. Large siblings

Use first $\beta^{10000}\le n\le e^{2B\beta}$.
For a list of $M$ distinct origins and corresponding
single-cell columns $v_\tau$ at width $n$, let $P$ be
any common random orthogonal projection with
$\mathbb E_m\operatorname{rank}P/M\le C\beta^4/n$.
The [translated rank bound (1)](overlap_thermal_probe_rank_dec24.md)
takes the form
$$
 \frac1M\sum_{\substack{\tau\\\mathrm{origins}}}
                    \mathbb E_m\|P v_\tau\|^2
 \le C\ell^{30}\left(\frac{\delta}{1+\log n}+\eta+\beta^{-8}\right).
                                                                    \tag{3}
$$
To verify the changed inputs, use the
[translated columns (1)–(3)](overlap_thermal_probe_translates_dec24.md)
with $k$ largest such that $16d\,2^k\le n^{1/16}$.
Here $d\le C\beta^{44/25}$, so
$c(1+\log n)\le k+1\le C_B\beta$ and the list fits
in a quarter period. Lines (5) gives the squared
conditional errors at the selected binary height.
The phase averaging and the order of revealing the
selected lines use the fixed exterior and no probes.
The three-digit test retains the unsuccessful fraction
at most $(23/27)^{\lceil60\log\beta\rceil}\le\beta^{-8}$.
Its widths $h$ still obey $h\le C q\beta^{205}$ and
$9h\le n$ at each ternary residue $q\le n^{7/8}$.
The classwise off-block Gram estimate remains
$C(h/n)^4$ per squared entry. It uses the common line
order, not a separate product law at every origin.
The two-axis refinements at each of the seven powers
through $n^{7/8}$ cost $C\ell^{28}$, with the same
$\beta^{412}n^{-1/4}\le\beta^{-8}$ and
$\beta^4 n^{-1/2}\le\beta^{-8}$ errors. This recovers
(3). The only length-dependent information inputs here
are the two costs of lines (5).

For a pair of siblings separated along one axis put
$l=\lfloor n/\beta^4\rfloor$. Delete the last $4l$
layers on the left. Use its $l$ translates in that
axis together with all $N^3$ transverse translates of
both cells as in [descent §1](overlap_thermal_probe_descent_dec24.md).
The column error is $C\beta^{-2}$. The common pair
of cuts at $-2l$ and $N/2$ fits since $d<l$ and
$3n\le N/32$. The last inverse block of cuts §3 gives
two common range projections of equal rank $r$ with
$$
       \frac{\mathbb E_m r}{N^3l}\le C\frac{\eta}{l}
                                    \le C'\beta^4/n .
$$
The cross block has retained norm at most two and
discarded norm at most $Ce^{-C_3\beta}$. Use
$2xy\le x^2+y^2$ on the two projected norms and (3).
Translation back including the temporal signs gives for
two columns with their own corner transports
$$
 \mathbb E_m|\langle v_1,B_t v_2\rangle|
 \le C\left[\beta^{-2}+\ell^{30}
                 \left(\frac{\delta}{1+\log n}+\eta+\beta^{-8}\right)\right].
$$
Restore the upper transports by the nine color matrix
units on each side with scalar coefficients bounded by
one. This uses the absolute value inside the expectation.
The sibling weights of §1 and $\log n\le 2B\beta$ give
the total price
$$
         C\left[\beta^{-1}+\ell^{30}
                  (\delta\ell+\beta\eta+\beta^{-7})\right].         \tag{4}
$$

## 3. Above the inverse mass

For any two site sets $E,F$ the exponential kernel of
$A$ implies $\|SAS^{-1}-A\|\le Cct$ for
$S(x)=e^{ct\,\mathrm{dist}(x,F)}$ and small fixed $c$.
Use the two Schur sums. The two resolvents
$t(A\pm\mathrm i t)^{-1}$ then have conjugated norm
at most two, by the geometric series. Their difference
divided by $2\mathrm i$ in the order minus, plus gives
$B_t$. Hence
$$
                  \|E B_t F\|\le2 e^{-ct\,\mathrm{dist}(E,F)} .
$$
For $n>e^{2B\beta}$ delete $\lceil\sqrt{n/t}\rceil$
layers on the facing side of one sibling. The periodic
distance between the remaining supports is at least that
large since the parent has width at most $N/32$.
The price per level is at most
$$
             C\left[(nt)^{-1/4}+e^{-c\sqrt{nt}}\right].
$$
Here $nt\ge e^{B\beta}$, so the sum even through
infinitely many ternary lengths is at most $C e^{-B\beta/4}$.
This estimate uses only support and counting norm.

Combining §§1–3 gives (1), since $\sqrt{L/u}\le
C\ell\beta^{-\epsilon/8}$ and every other loss in
(2),(4) is smaller eventually. The bound uses neither
fieldwise optimization nor an inverse on the massless
kernel.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
