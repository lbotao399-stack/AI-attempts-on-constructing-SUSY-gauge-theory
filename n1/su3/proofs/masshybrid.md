# A short isolation gain at arbitrary elementary degree

OpenAI Codex, 2027-01-01. D01.2, C14.2. Use
[the short isolation argument §§1–2](../../research/mass_gap_d01_common_residual_trajectory_20261229/probes.md)
and [the endpoint count §§1–3](../../research/mass_gap_d01_common_residual_trajectory_20261229/paths.md)
with [hybrid](hybrid.md), [smoothing](smoothing.md)
and [seastop](seastop.md) §1. Here the history
is the **first** one, ratio $\ell$, depth $n$,
$y=y_n$ and $t=\lfloor(\log_\ell\log y)/8\rfloor$.
At fixed period $K_t=\exp(C(1+y_t+w_0)V_t)=y^{o(1)}$.
Write $Q$ for a variable fixed polynomial in $1+y$.
The mass here is the real value $m=a\rho$ of sea
(1), at the same original spacing. Use the bracket
of sea §2.

## 1. Specified sites

Let $b$ arbitrary summed local rows of hybrid §1
with envelopes $Q a^{5/2}$ accompany $j$ unscaled
specified coordinates. Deterministic exclusions
on local rows are allowed. Put $k=b+j$.
Designate any set $A$ of the specified coordinates
each at least $R=\lceil a^{-1/8}\rceil$ from
every other specified coordinate. Then
\[
 [\|T^m_{I,t}\|]_m\le
        K_t[Q(1+k)^2]^k a^{2b/5+|A|/10},
                 \qquad 1\le k\le a^{-10^{-6}} .                  \tag{1}
\]
Use the unscaled centered output, or include its
physical factors. Its evaluation by the signed
complete row costs $2^{8V_t}$, absorbed in $K_t$.
By sea (5) work on both positive lists, increasing
each site pair to the sum over eight colours.
The partner of a local direction is a second
summed row. Extract the pure numerical exponent
as in seastop. The pure hits after $r$ steps
cost $\le Q\rho\,a\ell^r$ including nonlinear
orders by seastop §1.

Give local rows radius $a^{-2/5}/(1+k)$.
With no specified sites the two bounds $D_r,B_r$
in hybrid §2 persist. A nonlinear occurrence
linear in local terms has extra multiplier at
most $Q\rho$ after the sum over mass companions,
absorbed into the strict slack there. Products
of two local terms keep the same quadratic bound.
One local term is odd, so the scalar and final
sums still cost $Q d^4 a^{1/5}$ and
$Q V_t a^{9/10}$. This applies on the first
held stencils too, where only those stencils
carry the change of variables of hybrid §1.

Start site labels at $1/[Q_0(1+k)]$ with $Q_0$
a larger polynomial. On designated labels
increase by a cumulative $\ell^{2\min(r,r_*)}$,
$r_*=\lfloor\log_\ell(a^{-1/10})\rfloor$.
Before a meeting with a second site sum that
label over anchors. Its linear multiplier in
current radii is at most $C\ell^{-1}$
since the starting sum already includes the
children. The differentiated connected estimate
adds at most $Q(D_{r-1}+\rho a\ell^{r-1})$
at fixed $\ell$, giving a total below $1/2$.
The first step totals at most $Q/Q_0$.

At the first meeting with another site, pay
the entire missing radius for each designated
singleton out of the spare cover in variation
§3. Indeed through $r_*$ their disjoint balls
of radius $R/(4\ell^r)$ up to rounding must
each be crossed by the connected support on
the current mesh. Thus for $p$ new such sites
the price is bounded by
$a^{-p/5}\exp(-cp a^{-1/40}/Q)\le1$.
Record the site positions also when local
or pure mass positions are present. After
this charge use final radii for the joined
group. Do not charge the same ball again.

A scalar at just one designated site without
either local or mass spectators is zero by
the two charges modulo six. Otherwise charge
the **first** meeting with either kind. The
total through $r_*$ even at full radius costs
\[
       (Q/Q_0)Q a^{-1/5}
                 \sum_{i=0}^{r_*}(D_i+\rho a\ell^i)=o(1)
\]
using the preceding geometric multiplier. This
includes the scalar from one mass at the site.
For all remaining site terms, including new
numbers, at total input cost $B'$ the linear
factor is at most $C/\ell$, the nonlinear
bound $Q(B'+D_{r-1}+\rho a\ell^{r-1})B'$
by rooting at one site as in hybrid. Increase
$Q_0$ to keep the multiplier below $3/4$.
All radii estimates are independent of the
truncation degree, with the same 32-slot
restriction before overcounting. Seastop §3
bounds the evaluation including the denominator
by $K_t$ times the exponential of the extra
sums. Undo the radii and take square roots
in sea (5). Each designated label supplies
at least $\ell^{-2}a^{-1/5}$ before the
square root. This proves (1).

## 2. A private path at growing degree

For a monotone private stretch of $H=\lceil
a^{-1/20}\rceil$ bonds use smoothing §4 with
$b'=\lceil400 k\log(1/a)/\log y\rceil$ segments
for $k\le a^{-10^{-6}}$. We verify the
uniformity of the derivative input. In variation
(3) give the original $k$ sites zero lengths
and weights $(1+k)^{-1}$. For the extra derivative
or flag groups keep lengths with $\ell^{l_i}\le y$
as in bonds §2. After the prescribed displacements
there are $O(b')<a^{-1/1000}$ bounded groups with
separation at least $a^{-1/100}$. Below a fixed
fraction of this distance in scale, only one
group can project to each parent. Later even
the sum $C b' y^{3-2\epsilon}\ell^{-(3-\epsilon)r}$
fits variation (3), $\epsilon=10^{-9}$.

Use sea (5) in variation. The extra pure hits
are at most $Q\rho$ and the part of the single
pair with positive mass degree has at most
$Q\rho$ times the current weight of variation
§3 by the geometric singleton argument of
seaprobes §1. All its remaining radius costs
at most $y^3$. Multiple groups use the old
cover. The estimates with all event indicators
thus retain the same costs per original label
and derivative group. The mass term in the
localized equation costs at most
$C y^{2\epsilon}m\lceil y^{1/32}\rceil$ and a
varied kernel has the extra factor $1-m$.
Undoing physical scaling through all output
slots and derivative pairs costs a bounded
factor since $m(k+b'+32V_t)\to0$.
The tails in bonds (2) still fit because
$k+b'<a^{-1/2000}$ and the extra logarithmic
price is only $O(k\log(2+k))$. Hence smoothing
(4), with the actual conditional gauge laws
and the original massive ket inside, costs
\[
          K_t [Q(1+k)]^k y^{-b'/32}\le K_t a^{8k}.
\]
The exterior multiplier must be independent
of the selected bonds. The bounded-group
regime of smoothing §4 is unchanged by the
same argument and gives arbitrary inverse
powers of $y$ at $h_*$ for the empty word.

## 3. Summing the paths

For all $k\ge1$ on the entire class of hybrid
§3, and any fixed $C'$,
\[
     K_t^{C'}[\|T^m_{I,t}\|]_m
                \le [C a^\epsilon(1+k)^{9/10}]^k.                 \tag{2}
\]
First take the signed complete reading at
$k\le a^{-10^{-6}}$. Independent root rotations
preserve the mass factors. As in hybrid §3
unpaired roots vanish and all root weights
cost at most $k^k$ at fixed widths. Use independent
uniform site counting with the prefactor
$C_d\sqrt a\,h_i^2$ on a path of box size $h_i$.

If a path of length at least $10H$ ends farther
than $10H$ from all other paths, inspect the
ball of radius $4H$ at that end. If empty of
local sites, expand all positions and use §2
on the segment from $H$ to $2H$ steps back.
The full prefactors cost at most
$(Q C_d a^{-3/2})^k$. Otherwise choose the
first local row there. These balls are disjoint.
Expand the chosen local sites into specified
coordinates at cost $Q a^{5/2}H^4$ each.
Restrictions on the remaining local rows
are deterministic after fixing these data.
The price per associated path and local row
is therefore $C_d Q a^{4/5}$. Every remaining
summed local row gains $a^{2/5}$ by (1).

For each other endpoint first test whether
another endpoint is within $2R$. If so the
conditional probability bound is
$\min(1,C(R/h_i)^4)$. Otherwise it is a
designated site in (1), also at distance
$\ge2R-4H$ from any chosen local site.
It is short or within $10H$ of another
path, with bound $\min(1,C(H/h_i)^3)$
by monotonicity on the bounded lifts of
hybrid §3. With pointers to the chosen
witnesses, drop one edge of largest bound
per cycle. Since every cycle has length
at least two, the remaining product is
at most the square root of the original
product. Integrate leaves first. Extra
exclusions can be dropped after (1).
The two prices including their prefactors
are then at most
\[
 C\sqrt a\,h_i^2\min(1,(R/h_i)^2)\le C a^{1/4},
\quad C a^{.6}h_i^2\min(1,(H/h_i)^{3/2})
                                  \le C_d a^{1/40}.
\]
All widths, partitions, obstruction choices,
pointers and the costs in (1) together fit
$[C_d Q(1+k)^{10}]^k$. Thus the signed bound
is at most $K_t(Ca^{1/100})^k$. For
$k\le a^{-10^{-6}}/2$ apply it on the two
complete lists in sea (5) of sizes at most
$2k$ and take square roots. Empty lists cost
$K_t$. The slack absorbs the fixed powers.

For larger $k$ use $p=32V_t$ output coordinates.
After division by the positive $p_m$ each
of the $2^p$ components costs at most
$(k+p)^{(k+p)/2}$ pairings with each row
divided by $\sqrt m$ by sea (3). The output
row norms cost at most $\exp(C_d(1+n)^C)$
by the finite products. Together with the
excess pairing count and all output subsets
their price is at most
$\exp(C_d(1+n)^C+C p\log(2+k))$, of bounded
$k$th root in this range. Integrate once
against the one $p_m$. Each input has norm
$\le Q\sqrt a$, leaving $C Q\rho^{-1/2}
(1+k)^{1/2}$ per input. Here
$Q\rho^{-1/2}\le a^{-10^{-8}}$ eventually
by sea (1). The extra $(1+k)^{2/5}$ pays
this with room for $a^\epsilon$. This proves
(2) without any uniform inverse bound at
zero mass.
