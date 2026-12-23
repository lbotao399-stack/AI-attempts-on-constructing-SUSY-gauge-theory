# Transverse smoothing of the actual overlap test rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14 and D01. Li Botao, operator. OpenAI Codex
GPT-6 /root, 23 December 2026 UTC. Keep [the task and input](overlap_thermal_rows_target_dec23.md)
at **cc0f00772022d52a1d23500ce5b8a42cce0e0ad5**.

## 1. Common event

Use the fixed or growing torus in the target. Allow either of
its two paths, at any one ternary cell width $u$ with
$\beta^2\le u\le b$ and any translated cell origin. The path
uses the offsets inside this cell and the same cutoff $P$ as
there. For a spin-color column $f$ with bounded coefficients
set
$$
        v(x)=a^2 R_x^T f(ax).
$$
Thus the ordinary smeared physical row is $\sqrt a\,v^T$
in the bilinear source pairing. For estimates on complex
columns either conjugate is allowed. We allow $\|f\|_\infty\le1$
and Lipschitz constant at most one **in physical coordinates
on each cell separately**, including an arbitrary jump at
the boundary. Bounds on other fixed balls follow by scaling.
Use consistent lifts for the seam. The claim allows all such
$f$ simultaneously, including a choice after seeing the links.

Let $T_1,T_2,T_3$ be the original positive covariant spatial
shifts, in this order, and put
$$
 h=\lfloor\beta^{1/25}\rfloor,\qquad
 K_h=h^{-3}
 \sum_{\substack{0\le i,j,k<h\\\mathrm{spatial\ offsets}}}
                      T_1^i T_2^j T_3^k,\quad
 L=\lceil\beta\ell^2\rceil,\qquad
 s=\ell^{33}\beta^{-3/2}.
$$
Take the counting norm on the fine columns, including the
given spin and color metrics. There exists an event common
to these rows and widths on which
$$
 \boxed{\displaystyle
    \|K_h v\|_2^2\le C d^4\big(h^{-3}+\beta^{-1/6}\big),
    \qquad \sum_{p\ {\rm faces}} E_p\le C V/\beta .}                 \tag{1}
$$
For any fixed $B>0$, its complement has probability at most
$e^{-BVs}$ simultaneously in the sense of the same event
for each $\mathbb P_m$, $0\le m\le1$, for all large cutoffs.
Here $E_p=1-\operatorname{Tr}_{\mathbf 2}U_p/2$ and $d=aN$.
The second inequality charges rough bonds. We prove the
first without conditioning the Majorana probability on a
single bond.

## 2. Two distinct offsets

In the squared norm the equal offsets cost at most $d^4/h^3$.
For a fixed pair of distinct offsets the two endpoints of
each inner product are at the same time on different spatial
lines. The connecting factors from the shifts use spatial
links only. For now take deterministic $f$ and remove the
common factor $a^4$ from each summand. Its modulus is at
most one. The endpoints whose time offset in their cell is
less than $L$ together cost at most $V L/u$. Both remaining
paths end with an entire interval of $L$ forward time bonds,
for $P\ge L$. Every earlier time bond in either path precedes
that interval in the lift starting at the time origin of
the grid. This is true even for the displaced $x$ run of the
six-run path. A prescribed sign along the path is harmless.

Work first under the pure probability $\mathbb P_{\rm g}$.
Choose a parity of the sum of the three spatial coordinates.
Free **all** temporal bonds on lines of this parity, and
condition on every other link. Since the periods are even,
no face contains two free bonds. Their pure conditionals
are independent. Keep just the terms whose first endpoint
has the chosen parity and repeat for the other parity.
Whether the second endpoint is free or fixed is immaterial.
Call a free bond good by [the six-staple test §2](overlap_straight_grid_dec22.md),
blob **e9d4e6e78cc72e85cda82244e4c20c289faf3ce4**.
This is measurable in the conditioning links. At a good
bond the adjoint mean has norm at most $1-c/\beta$. A failed
bond requires some incident face of deficit at least a fixed
positive constant, by using the actual link as a trial common
center. On the energy event in (1) at most $C V/\beta$
bonds fail. On the first line of a term discard windows
with fewer than $L/2$ good bonds. Each bond is in at most
$L$ windows at its spatial position, so this costs at most
$C V/\beta$ terms. The discard rule itself uses only the
conditioning links. Do not condition the following concentration
argument on the energy event.

Separate terms into $L$ lists according to end time modulo
$L$ on the lift. Within each list reveal the corresponding
disjoint intervals in increasing order, including any unused
earlier bonds before a reveal. Given the past and conditioning
links, a surviving term uses the new free variables only on
its two endpoint lines. Its conditional mean has modulus
at most $e^{-cL/(2\beta)}$, by the adjoint product on the
first, independent of the second. The prefix may depend
arbitrarily on the past. Each new line of this interval
appears in at most two terms since each fixed offset is
a translation. For either real component of the sum at
this time, changing one line changes the sum by at most four.

## 3. Concentration at the cost of the full determinant

Expose the independent lines of one interval successively
inside its conditional mean. Each increment of the Doob
martingale has conditional range of length at most four.
By the bounded-variable exponential inequality, the moment
generating function of the sum minus its conditional mean
is at most $\exp(C z^2 N^3)$ for real $z$. Iterate in the
time order of §2. There are at most $1+N/L$ reveals per
residue. The sum of the centered terms there has tail
$$
   \mathbb P_{\rm g}\!\left\{|\text{centered sum}|>
                    \frac{V\beta^{-1/6}}L\right\}
       \le 4 \exp[-c V\beta^{-1/3}/L] .                              \tag{2}
$$
Apply the real bound to both components. This argument centers
each time sum on its own past. Using one independent product
for all the full paths would ignore their shared prefixes.
Sum the errors over the residues and parities, and bound the
conditional means by their absolute estimates. Since
$L/u\le C\ell^2/\beta$, the total cross term has modulus at
most $C V\beta^{-1/6}$ before the factor $a^4$.

For uniformity use a deterministic sup norm net of mesh
$C\beta^{-1/6}$ for the columns before transport. Subdivide
each physical cell into cubes of side at most $\beta^{-1/6}$
using $\lceil au\beta^{1/6}\rceil$ equal intervals per axis.
Round the values on one representative of each occupied
subcube in the fixed spin-color frame. Its net has logarithm
at most
$$
        C\ell\left(V/u^4+d^4\beta^{2/3}\right)=o(Vs).
$$
The rounded functions need only the uniform bound two in
(2). Restoring them costs $C V\beta^{-1/6}$ by the pointwise
bound. There are polynomially many origins, pairs of shifts,
widths and both path orders. The log cost of the union remains
$o(Vs)$. Finally
$$
 \frac{\beta^{-1/3}}{Ls}\ \ge\ c\beta^{1/6}\ell^{-35}
                 \longrightarrow\infty .
$$
The pure failure probability of the second part of (1) is
at most $e^{-cV}$ by [the face exponential bound §2](../joint65_20261211/overlap_physical_tails_dec12.md),
blob **92039632f5cde84b7544a7acff655c59e5091c05**, taking
the constant in (1) large enough. The pure probability of
failure of either bound is thus at most $e^{-A V s}$ for
arbitrary fixed $A$ eventually. The [full pressure bound (1)](overlap_corner_pressure_dec19.md),
blob **c803fd944a22911d4191ad468db5e5b9b25425d4**, gives
$$
     \mathbb E_{\rm g}\sup_{0\le m\le1}
             (Z_{\rm g}p_m/Z_m)^2\le e^{C V s},\qquad
             Z_{\rm g}=\int d\mu_\beta ,
$$
since the clip dominates $p_m$. Cauchy–Schwarz gives the
claimed estimate, even with the supremum of the normalized
densities in the integral. This proves (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
