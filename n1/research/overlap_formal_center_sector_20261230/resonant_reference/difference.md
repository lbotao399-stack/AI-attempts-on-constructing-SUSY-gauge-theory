# Removing local dependence with a fourth difference

Continue [the block calculation](block.md). We use the unmarked
bounds in [the input statement](README.md), but **no** vanishing
of a generated four-letter coefficient on the resonant color. In
particular a norm $O(w_s)$ alone need not be small compared with
$n^2\delta^4$. Locality and the ability to evaluate the same
unmarked density at an intermediate resolution are essential.

Fix a first period $d=3^i$, $0\le i<k_0$. At the original base
parameter $x$ take
$$
 s_*=\lceil\log_L((\log x)^2)\rceil,\quad
 n=n_0dL^{s_*},\quad \delta=x^{-3/5},\qquad \eta=x^{-4}.             \tag{10}
$$
Use the density at level $s=s_*$ for every $J\ge s_*+1$.
This observes the same fitted trajectory. No parameters at any
level are recomputed. In the proof of the uniform estimates let
$x$ be sufficiently large in the original hierarchy. Then
$n\asymp_L(\log x)^4$, $n/b_s\gtrsim_L(\log x)^2$,
$w_s=x^{-1+o(1)}$, and $V=n^4$. Below $\mathfrak p(n)$ may
increase between lines and denotes a fixed polynomial with constants
depending on the fixed $L,h_*$ and source bounds. Its degree is
independent of $J$, $x$ and the number of slots.

For the whole parameter cube $[0,\delta]^4$, multiply the cover
links in (1) on the right by the **same** arbitrary cover field
$V'$ within chord $\eta$ of identity on each independent link.
Extend $V'$ by deck conjugation. All these configurations have
corrected plaquette chords $O(\delta/n+\eta)$, far below
$\tau(x_s)$, with any fixed polynomial loss in $n$. In particular
the all-good conditions in the input statement hold, the final
repair is inactive and the exceptional packing is one. This uses
only the link and local plaquette tests on lifted charts. Full-period
holonomies may be large.

## 1. A nonsingular normalization for *all* excited words

On this cube include all scalar entries of the true regular log
$R_s$ and define
$$
 {\cal F}(U)= A_*^{-1}
   \langle\Omega_+,E_P(e^{R_s(U)})\bigwedge(1+C(U))\Psi_{P(U)}
   \rangle.                                                        \tag{11}
$$
Here the classical, stationary scalar and common compensation are
outside. The $A_*$ in (4) is a fixed number for this resolution and
mesh. In this file $\mathcal F(U)$ denotes a function, whereas
$\mathcal F$ as a subspace in the block calculation denotes the
tilted reference plane. We never use the reciprocal of (11) or
of any physical vacuum on a single configuration.

For an ordered list of $l$ projected slots write $W_l(U)$ for
(11) with the exponential replaced by that word. The label
coordinates are fixed, all coefficient functions stripped away.
A/occupied_rotation §4 evaluates the particle and hole letters
by creations and removals on the $1-P$ and $P$ columns. For a
product use the formal exterior multiplication first, or take
the ordered product since these two ranges are orthogonal.
Under the original choice of large letter weight we have
$$
 |W_l|\le 2 h_*^l,\qquad
 |\partial_{t}^{\alpha} W_l^\circ|\le\mathfrak p(n) h_*^l
 \quad (|\alpha|\le4),\qquad
 |W_l-W_l^\circ|\le\mathfrak p(n)e^{-c_Ln}h_*^l .                   \tag{12}
$$
The circle omits only the long stationary displacement rows of
block §2. The same first variation bound holds on unit-supremum
jitter paths for the circle. We give details because crude norm
bounds followed by division by $A_*$ lose exponentially in $V$.

Take $T_0=\bigwedge(1+X)$ from the free graph in block §3.
Then $\langle\Omega_+|T_0=\langle\Omega_+|$ and
$(1+X)^{-1}=1-X$. Put
$$
 D_U=(1+C(U))P(U)P^0+1-P^0,\qquad
 L_U=(1-X)D_U(1+X).
$$
The normalized ket in (11) equals $j\,\bigwedge D_U T_0
\Omega_{\mathcal F}$ before insertions. Moving $T_0$ to the left
therefore leaves $j\,\bigwedge L_U\Omega_{\mathcal F}$
and the slots conjugated by $T_0^{-1}(\cdot)T_0$. The creation
columns acquire $1-X$ and removal columns $1+X^\dagger$ in the
test-vector convention of A/division_small 149–174. At the flat
field each such column has norm $\le c_*$ by the site estimates
for $X$ and the flat projection column sums. The change costs
$O_L(n(\delta+\eta))$ by block §2. Take the initial $h_*$ with
a fixed margin above $c_*$, the same kind of choice as in
division_small. The constants here are bounded before $L$ since
the free strip and the punctured shell estimate are uniform.
A unit-column creation or removal has operator norm at most one.

Indeed $\|L_U-1\|\le C_L n^2(\delta+\eta+e^{-c_Ln})$.
The operator norm of the exterior map on the reference degree
is bounded by $(1+\|L_U-1\|)^{6V}=1+o(1)$.
This step uses $n^6\delta=o(1)$, ensured by (10).
Similarly $j=1+o(1)$. For derivative bounds, differentiate the
tensor power and restrict to the antisymmetric tensor subspace.
At most four factors are differentiated, with $O((1+V)^4)$
placements and polynomial bounds per changed matrix by block §2.
For $j$ use the derivative of the log determinant of its Gram
matrix, whose inverse has norm $\le2$, and the same fixed-order
argument. In the word at most four letters are differentiated,
with placement loss $O((1+l)^4)$ absorbed by the margin on
$h_*$ (or by the finite $O(V)$ exterior degree for nonzero
products). For the last bound of (12) telescope the exterior
map once using $\|C-C^\circ\|\le C_L e^{-c_L n}$. These estimates
prove (12). In particular the four-mode degeneracy contributes
no inverse powers of the very small lifted eigenvalues.

## 2. Which errors can survive four switches?

Use the actual recorded all-good regular expansion
$R_s=\sum_i r_i(U)e_i$, where $e_i$ is an ordered formal
monomial of length $l_i$, including length zero. Let $M_i$ be its
connected cover count. Include the sites of all arguments and
decisions. The slot projection in $E_P$ is outside $r_i$. The
exponent-one regular bound is used only through
$$
        \sum_i e^{M_i} h_*^{l_i} \sup |r_i| \le C V w_s .           \tag{13}
$$
Use fixed recorded labels and their original allowed all-good
domains, zero-padding across absent branches as in
A/occupied_reset 331–348. The supremum here can even be taken just
over the 16 vertices of one jitter cube. If a norm is evaluated
after summing absolute label costs at each fixed field, adding the 16 norms suffices.
Here the list is common to all vertices. Take the absolute sum
over labels and monomials before any cancellation between different
decision supports. The number of vertices costs only a fixed constant. No derivative
of $r_i$ is required. In particular no estimate on the fourth
derivative of the regular effective log at its shrinking gauge
radius is being imported.

Choose $c_1>0$ so small that $M_i<c_1 n/b_s$ implies the reads
of $i$ meet at most one of the four switch slabs. In fact the
diameter of a connected $b_s$-ball cover is bounded by
$C b_s M_i$. The same argument includes the one-step margin for
link endpoints and the final flag predicate, which is constant
here. Fixed chart and orientation choices use the recorded
representatives. Thus, on the vertex cube with $V'$ fixed, such a
coefficient is a function of at most one switch. The longer
entries have total weight at most $C V w_s e^{-c_1 n/b_s}$.
It is essential to use the actual dependence support including
all decisions even when a projected slot disappears.

Expand $e^{R_s}$ with its original factorials and exact signs.
The uniform majorant for order $k$ after (12) is
$2(C Vw_s)^k/k!$. After applying the alternating sum, the total
contribution of products containing a long entry is bounded by
$\mathfrak p(n)w_s e^{-c_1 n/b_s}$, by designating such an entry.
Orders $k\ge3$ cost at most $\mathfrak p(n)w_s^3$. Replacing
$C$ by $C^\circ$ in all word values costs at most
$\mathfrak p(n)e^{-c_L n}$ including order zero.

In a product of $k=1,2$ short entries let $T$ be the switches they
read, so $|T|\le k$. Fix the values of those switches, keeping
the coefficient outside the difference on the other switches.
The latter difference applies only to the smooth normalized
slot value $W_l^\circ$. The fundamental theorem of calculus in
each missing variable and (12) give a bound
$\mathfrak p(n)h_*^l\delta^{4-|T|}$. Sum over the at most
$2^{|T|}$ fixed choices and then over labels using (13).
This uses absolute convergence, allows shared arguments and
includes the scalar entries. It does not compare values of
different gauge integrals.

In order zero the common jitter changes the 16 values from (9)
by at most $\mathfrak p(n)\eta$ using (12). Combining the bounds
gives the uniform inequality
$$
 \left|\Delta_4{\cal F}
   -\Delta_4(j\det B_{RR}\det E)\big|_{V'=1}\right|
 \le \mathfrak p(n)
  \left[\eta+e^{-c_L n}+w_s e^{-c_1 n/b_s}
            +w_s\delta^3+w_s^2\delta^2+w_s^3\right].               \tag{14}
$$
Both exponential terms decay faster than every power of $x^{-1}$.
The last three powers are bounded by
$x^{-14/5+o(1)},x^{-16/5+o(1)},x^{-3+o(1)}$ respectively.
In particular the right side is $o(n^2\delta^4)$ since
$\delta^4=x^{-12/5}$. Equation (9) now implies
$$
                  |\Delta_4{\cal F}|\ge (\mu^4/16)n^2\delta^4 .    \tag{15}
$$
For example, directly staying at side $n_0 d=O_L(b_0)$ would
leave $e^{-c_1 n/b_0}$ of fixed order in (14), which is
insufficient. This is the reason for the intermediate level in
(10). No extra interaction bound on a local four-slot coefficient
is hidden in (15).

## 3. From the difference to a positive marginal

At real data let $H_s(U)$ be the integral of the plus pairing of
the *actual* density over terminal tags at fixed level-$s$ links.
It is nonnegative almost everywhere by the nonnegative microscopic
Pfaffian and normalized gauge likelihoods, since the exact ket
transition preserves this pairing. No positivity is needed for
individual terms in $R_s$. On our all-good configurations the
regular coefficients have no remaining tag dependence. By the
source decomposition, for the original compensation
$$
 e^{-u_0^A}H_s(U)
   = e^{u_s^A-u_0^A-S_s(U)-I_s(U)} A_* {\cal F}(U) .
$$
All the scalar rows in this equality are the actual ones,
including any long stationary curvature loops. Any comparison
remainder kept as a scalar entry of $R_s$ is already in (13).
By A/reset (1),(7) and the absolute estimates of
A/division_small (1), Winding/comparison §5, the modulus of the
exponential is bounded below by $\exp[-C_{L,h_*}(1+x_s)V]$.
In detail, $|u_s^A-u_0^A|$ is bounded by
$C_{L,h_*}(1+\log x_s)\sum_{l<s} n_l^4$ on this trajectory.
The restored bare constant cancels in the difference. The
remaining action and occupied scalar have per-root bounds
$C_{L,h_*}(1+x_s)$ on these weak fields.

Take absolute values of the displayed equality, using positivity
on the left only. The sum over all 16 vertices is therefore at
least $e^{-C(1+x_s)V} A_*|\Delta_4{\cal F}|$ at almost every
jitter. Each map from independent cover jitter links to a vertex
is Haar preserving. Integrate over the full product of chord balls
of radius $\eta$, whose mass is at least $(c\eta^3)^{4V}$.
Even if their images overlap, the sum of their 16 integrals of a
nonnegative function is bounded by 16 times its full integral.
This proves the **first-period supplier**
$$
 \begin{aligned}
 D^B_{i,J}(z)=e^{-u_0^A}z_0
 &\ge \frac{\mu^4}{256}\,n^2\delta^4
     (c/n)^{6V-2}(c\eta^3)^{4V}e^{-C(1+x_s)V} \\
 &\ge e^{-A_0 V_0}\qquad
 (0\le i<k_0,\ J\ge s_*+1,\ z\text{ real},\ |z|\le1/8).
                                                                    \tag{16}
 \end{aligned}
$$
Here $V=L^{4s_*}V_0$, so one can take
$A_0=C_{L,h_*}(1+x)L^{4s_*}$ after increasing the constant.
It is independent of period, class and depth for the fixed
fitted parameters. It can be very large. We have not changed
the normalization of any inserted word. Positivity was used
only to bound the original integrated empty coefficient.
