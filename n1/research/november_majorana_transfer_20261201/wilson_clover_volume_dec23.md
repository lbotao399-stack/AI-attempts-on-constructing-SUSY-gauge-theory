# Removing the outer volume bound for local electric and magnetic clovers

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18, D01, D04 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the full search interval, signed law and insertions](wilson_clover_crowded_dec23.md)
at **d4f8d516cbef3047d3bf2a634bf4d795e27e3ae2**.
We now allow
$$
 a=(36\cdot3^j)^{-1},\qquad N=36\cdot3^i,\quad i\ge j,\qquad
 c_0\log(1/a)\le\beta\le C_0\log N,\qquad
                        \beta\sqrt a\longrightarrow0 .              \tag{1}
$$
Here $c_0,C_0$ are fixed positive constants. In particular
$\beta=4\log(1/a)$ allows **all** larger ambient sides.
Use tests in a compact lifted box with fixed margin from
the seams. The spatial support, enlarged by a fixed
number of lattice steps, contains at most $C a^{-3}$
bonds. In the following estimates $a$ is sufficiently small.
We need no lower bound on $\beta/\log N$.

## 1. The price of arbitrary adjacent static charges

For $p'$ static factors of [crowded §1](wilson_clover_crowded_dec23.md)
we have
$$
                  \|G_R\|_{2N}^2\le e^{C p'}\tau .                 \tag{2}
$$
To verify the volume uniformity, decompose into irreducible
site lists $l$ as there. For any list with positive trace
and a doubled spin $k\ge15$ use
[local spins (6)](wilson_static_sectors_dec20.md),
blob **3529e4c5c0f9a556957bc9fdd39e1848706df8a7**,
with the parameter two and thermal period $N$.
Among the output lists at least one has transfer norm
at least $(1+k/(216\beta))3^{-1/N}$ times the input
norm. This is strictly larger for large $N$ since
$\beta\le C_0\log N$. Site parities stay fixed and total
doubled spin cannot increase. The set of such lists at
fixed cutoff and input count is finite. Iterate to a
list with maximum label fourteen.

Keep the input fundamental bonds modulo two, at most
$p'$ bonds of degree at most six. At each vertex their
end factors contain the representation of the required
parity with label zero or one, by pairing ends locally.
Append adjoints at that vertex to reach the terminal
label by highest spin. This takes at most $p'$ adjoints
in all and at most seven per vertex. The tensor thus
contains the terminal list. Equivalently realize each
adjoint by two additional fundamental pairs on the
positive first-axis bond, retaining the triplet here
and singlet at the other end. The total incidence is
bounded by $6+4\cdot7$. The transfer trace on a summand
is bounded by that on this full tensor. Use
[static pairs (6)](wilson_static_pairs_dec19.md),
blob **3dd5c957085c1588b6efc8c0719a9208ee4adf32**,
on at most $3p'$ pairs. Its limit uses only
$N,\beta\to\infty$ and $N/\log\beta\to\infty$ at this
bounded incidence, before the last specialization of
that section. It follows from [the static limit](wilson_static_limit_dec19.md),
blob **85757165f0523f67c7a0280134049a407146bb45**.
The required inequalities hold throughout (1).
Restoring all input multiplicities costs at most
$4^{p'/N}$ in the transfer norm. This proves (2),
including repeated charges at one site.

## 2. Only the bonds in the support need an electric cutoff

Let $L$ in crowded §1 use just a deterministic list of
at most $C a^{-3}$ spatial bonds containing every possible
angular derivative of that half. For each fixed $s>0$,
$$
                      \|G_R L^s\|_{2N}\le C^{1+p'}\sqrt\tau .       \tag{3}
$$
For a set $E$ in this list fix the tuple of doubled
electric spins $j_e$ on it. Denote the projection by $P$.
Use [the exact compression (2)](wilson_static_electric_dec20.md)
with the added doubled spin on $e$ equal to $j_e$.
This identity uses only the normalized character and
holds for every spectator space. The summand of output
spin zero in its multiplier is
$$
      \frac{\lambda_0}{(j_e+1)^2\lambda_{j_e}}
                         \ge (j_e+1)^{-2} e^{d(j_e)/4}
$$
by the adjacent Bessel ratios there. The enlarged
representation is a summand of the tensor obtained by
adding $j_e$ fundamental pairs per selected bond.
Use (2) for the enlarged tensor, positivity of all the
multipliers and compression in Schatten norm $N$.
This gives
$$
 \|G_R P\|_{2N}^2=\|G_R P G_R^\dagger\|_N
 \le e^{Cp'}\tau
       \prod_{e\in E\ {\rm bonds}}
         (j_e+1)^2 e^{Cj_e-d(j_e)/4}.
$$
Now take $E$ to be the exact set with $j_e+1>A\beta$.
Further projection on the remaining bonds is contractive.
After taking square roots and restoring $L_e^s$, the sum
on each selected bond is bounded by $e^{-c A\beta}$ for
sufficiently large fixed $A$. Indeed $\log(1+j/\beta)$
on this range beats the constant $C$ in the exponent
and leaves a geometric tail in $j$. The product after
summing the sets is bounded by
$(1+e^{-cA\beta})^{C a^{-3}}\le C'$ by the lower bound
in (1). This proves (3). All sums of projected halves
converge in norm by the same estimates. The polynomial
argument in crowded §2 has degree zero on all other
bonds. Thus **both** conclusions of crowded (2) hold
in (1), with no change to the insertion order or weights.

## 3. A single occupied interval at bounded cost

For a clover–gluino take spatial weights bounded by
$a^{3/2}$ and for a quadratic scalar by $a^3$.
At one specified time let $M$ be its normalized marked
interval between the two exterior kinetic square roots,
on $s'$ consecutive slices containing the mark and all
ends of its transitions, with $s'$ fixed. As in crowded §2
divide by $\tau^{s'}$. Let $\rho=T^N/Z_1$ for the
neutral kinetic transfer $T=G_1^\dagger G_1$ and let
$u=\operatorname{Tr}(\rho^{1-s'/N} M)$. Then
$$
 \boxed{\begin{aligned}
 &\|M\|_{N/s'}\le C,\qquad |u|\le C,\\
 &\|\rho^{(N-2s'-v)/(2N)}
      (M-u\rho^{s'/N})\rho^{v/(2N)}\|_2\longrightarrow0
           \quad (v,N-2s'-v\longrightarrow\infty).
 \end{aligned}}                                                     \tag{4}
$$
Here $v$ is an integer. For the scalar the second line
holds also at $v=0$ or $v=N-2s'$. For the odd mark $u=0$.

We verify all volume-dependent inputs. Use
[local pressure (1)](wilson_local_pressure_dec20.md),
blob **649d4ab531e6b71d27bce8c1fa1363beb4fdc1d1**,
only on boxes of side $4\lceil\beta\rceil$ and only
with bounded static incidence. Its upper proof (2)–(9)
extends to (1) here. In detail the joint tail (2)
uses [thermal contacts §4](wilson_thermal_contacts_dec19.md),
blob **ad0040ffcc2d3a5a9f6e7eed54b2558fb9e373cc**,
with $\beta\le C_0\log N$, and [bounded incidence §2](wilson_static_multiplicity_dec14.md)
with arbitrary periods. The threshold in that tail
charges the number of bonds in the **selected set**,
without a union over the ambient torus. The shell choice
(3), hopping comparison (4), singlet count (5) and trial
vectors (7)–(8) are local. In the dimension sum of (6)
one only needs $\log(1+\beta)/N$ bounded. The restoration
after (9) uses the lower bound in static pairs (3) for
arbitrary periods. Finally $4\lceil\beta\rceil\le N/16$
eventually. This gives the same pressure cost $C\beta^3$
for small fixed weights in each such box.

With $b=\lceil\beta\rceil$, the spatial profiles and the
square roots of the absolute scalar weights obey
[local sheets (1)](wilson_local_sheets_dec20.md) up to
a fixed constant, since at most $C(1+1/(ab))^3$ boxes
meet the support and $ab\to0$. Thus the convex decomposition
in its §2 gives (4) there on both cuts, including fixed
translations. Use (3) here for the electric product,
enlarging the deterministic support by the fixed path
length. Three-lines as in local sheets §3 bounds the
magnetic and kinetic powers on each marked half in
units of $\sqrt\tau$. Explicitly, the nonnegative
magnetic weight $H$ and kinetic weight $Q$ of that
section each have a bounded exponential norm at a
fixed positive exponent on their respective sides of
$G_R$. Allocate one third of this exponent on each
side and use (3) at three times the required power of
$L$ with the last third. This bounds
$H^{i/2}G_R Q^{j/2}L^s$ for fixed $i,j,s$, since a
fixed power is dominated by its exponential and $L,Q$
commute. All static lists for one mark have bounded size.

For the odd mark the angular product and single
coherent insertion of local sheets §3 now cost $C$.
For the scalar apply the row and column proof of
[clover squares §§2–3](wilson_clover_squares_dec20.md),
blob **0ded78c62d44813eeb5687b1d91d69ae62e5c455**,
and [raw intervals §§2–3](wilson_raw_interval_dec22.md)
for the bounded path. These proofs use just the powers
above, bounded static lists and at most $s'$ direct sums
over spatial sites with cost at most $(N^3)^{s'/N}$.
The $3q_0/16$ term for a repeated temporal leaf remains.
This proves the first line of (4) by Hölder.

For the scalar, raw intervals (6) follows in this range
from [the fixed-width patch limit (1)](../joint65_20261211/wilson_patch_limit_dec12.md),
blob **626607a1cbf3dc60934ca61aba658e8ec6a4ce16**,
since $\|w\|_1\|w\|_\infty\le C a^3$ for its spatial
weight $w$. The same estimate at either endpoint and
log convexity of the squared norm give the second line
of (4). Its mean is the sum of the weights times the
infinite linear curl expectation, up to uniform $o(1)$,
by the same patch theorem. For the odd mark the square
is the reading of two reflected intervals with blank
gaps $v,N-2s'-v$. The central marks are a clover–gluino
and its adjoint, which reverses temporal leaves and
interchanges the two coherent spin rows. Both profiles
have bounded counting norm. Use [the sheet estimate (7)–(9)](../joint65_20261211/wilson_sheet_limit_dec12.md),
blob **4a02a828eed4a2d5f9a73ab9516ac700cc98cc26**,
at time distance $s'+v$ for symmetric padding, or
within a fixed number of steps of it otherwise.
Both cyclic distances diverge. That estimate already
allows the full upper range $\beta\le C_0\log N$.
This proves (4) without an ambient maximum over spins.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
