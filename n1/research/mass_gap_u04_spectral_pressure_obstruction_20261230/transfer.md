# Two estimates uniform down to the edge of the positive law

Use [Growth §§1–2](growth.md). Keep $j$ the moving start of the
linear probes and $b$ the fixed initial level of the terminal
plateau. Work at a candidate $N$. Constants and degrees of
polynomials $P_N$ may depend on the fixed prefix, $d$, $J$ and
the chosen exponents. They can increase a finite number of times.
A rapid error is smaller than any fixed negative power of $N$
on this plateau. In §2 the gain also pays every fixed inverse
power of $\rho$. All uncut insertions below enter before taking
the shared marked integral.

## 1. The linear readings at $0\le z\le\rho$

Use [Analytic §§1–3](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md)
at radius $\sqrt\rho$, as in
[Response §2](../overlap_adjoint_20261205/CriticalHeights/response.md).
Use $z$ as a **physical** mass variable. At every level $i$
through $b$, after factoring the common numerical mass exponential,
the nonempty pure mass increments cost at most
$P_N\sqrt\rho\,a_i$ per anchor. This uses the actual linear
column bound at order one and the $16p h_i^2$ bound at higher
orders. Even after the one-step hit polynomial this tends to
zero faster than every inverse power. In particular its
product with that polynomial can be taken at most $1/4$.

At $j$ use the same raw linear test exponent as in Growth.
Carry only test degree $h\le4$ and **all** mass orders. Let
$A_i(h)$ be the absolute rooted sum for $h>0$, with the
label-set sum inside the root bound. Retain the regular,
seed, forced and marked contributions and the cost of the
new scalar at birth. For $b\le i<j$ the original marked
join bounds give

$$
 A_i(h)\le P_N\left(
 A_{i+1}(h)+
 \sum_{\substack{r\ge2,\ h_1+\cdots+h_r=h\\h_\nu>0}}
                          \prod_{\nu=1}^r A_{i+1}(h_\nu)\right).
                                                                    \tag{1}
$$

Indeed designate the $r\le4$ occurrences carrying tests.
The ordered choices with $\ell$ additional pure mass inputs
cost at most $\binom{\ell+r}r 4^{-\ell}$ times the fixed
arity polynomial, summably in $\ell$. A designated
occurrence can itself contain any mass orders. The active
root and the other hits are those of
[Connected §§1–3](../overlap_adjoint_20261205/overlap_division_connected_dec24.md).
Dropping disjointness after taking the absolute values gives
the product in (1). The linear part includes the scalar and
the actual one-step field conversion. Mixed hits on the left
action at birth obey the same bound by
[Birth §§1–2](../overlap_adjoint_20261205/overlap_division_birth_dec25.md).
The per-label coefficients, test multiplicities through
degree four and $V_j$ are all at most polynomial, so the
start of (1) costs at most a polynomial.

There are $O_J(\log x)$ steps. Induct on $h$. Solving
the linear recurrence at any degree costs at most
$\exp(C_J\log^2(1+N))$ and its inhomogeneous terms contain
at most four already bounded factors. The numerical sums
emitted on these steps obey the same estimate with larger
constants, since each has at most $V_j$ roots. Their
exponential is taken only through degree four in the test
names. The pure mass numerical exponential has already
been factored out of every coefficient. The final absolute
evaluation occurs at **fixed** $b$ with the original unmarked
and packing bounds of Analytic §3. In units of the zero-mass
vacuum the remaining empty series is within $P_N\sqrt\rho$
of one in absolute series norm. Its inverse costs at most
two by the geometric series.

It follows that the sum of absolute normalized coefficients
at the proof radius is at most $\exp(C'_J\log^2(1+N))$.
When $0\le z\le\rho$, all strictly positive mass degrees
together thus cost at most
$\sqrt\rho\exp(C'_J\log^2(1+N))$. This is rapid. Restoring
$\sqrt{1-az}$ per centered slot changes the two and four
slot readings by rapid errors as well. Products of diagonal
means in the subtraction of Readings (5) cost at most
polynomial factors times these errors. In particular,
the passage to (3) of Growth has no factor exponential
in the growing $V_j$ and involves no sharply marked
coefficient at mass zero.

## 2. A stopped column error uniform over $0<z\le\rho$

Use the actual retained $B=B_{j,N}$, its upper comparison
$T=B_{j,u_*} M_{u_*} V_{u_*}\cdots V_{N-1}$ on the same
draw, and $\Delta=B-T$. Here $V_i$ **inside the product**
denotes the comparison step of
[Interval](../overlap_adjoint_20261205/overlap_window_interval_dec28.md).
Write $K_m=(1-D)D_m^{-1}$. We need

$$
    \sup_{0<z\le\rho}
     a\mathbb E_{az}\|\Delta K_{az}\|_{\rm HS}^2
    \ \le\ \rho^{-1} L^{-u_*/4}\exp(C_J\log^2(1+N)).              \tag{2}
$$

A bound for $m\mathbb E_m\|\Delta K_m\|^2$ by a fixed rapid
error, followed by division by arbitrarily small $z$, would
not prove this. We give the extra argument.

For a chiral coordinate $l$ at $j$ take $w=l\Delta$ with its
paired partner. Use the signed undivided same-chirality
polynomial $P_m(w)$ in
[Source §§1–2](../mass_gap_d01_vanishing_sea_mass_20261229/source.md).
For $m>0$ its value is $p_m m\|wK_m\|^2$. At zero mass it
vanishes by [Chirality (1)](../mass_gap_d01_common_residual_trajectory_20261229/chirality.md)
since the charge is two modulo four. Take the **empty**
lower component after propagating the pair. Let

$$
 Y(z)=\frac{e^{-b_N(z)}}{\mathcal Z_0}\int P_{az}(w)\,d\mu,\qquad
 Z(z)=\frac{e^{-b_N(z)}}{\mathcal Z_0}\int p_{az}\,d\mu ,
$$

where $d\mu$ includes the gauge density on the shared history,
$\mathcal Z_0=\int p_0\,d\mu$, and $b_N$ is the same extracted
pure mass scalar through $b$ as in Analytic. Thus $Y(0)=0$,
$|Z(z)|\ge1/2$ on the stated interval for late $N$.

Apply [Columns §§1–3](../mass_gap_d01_vanishing_sea_mass_20261229/columns.md)
**before evaluating the mass series**, with
[the stopped calculation §§1–3](../mass_gap_actual_slow_dense_profile_and_protected_noise_occurrence_20261230/D01/U08-1716-actual-stopped-moving-column-difference-local-mark-inverse-square-source-dec30.md).
In Columns (2)–(3) the positive mass degrees already use the
absolute mass-name radius, at least $\rho$. Each signed
difference is made on its own free index with the paired
rule, even inside a joined occurrence. At $j<\lfloor u_*/2\rfloor$
the two singletons and the joined marked increment are
bounded by $P_N L^{-u_*/4}$ in these norms. The stop is
$O_J(\log x)$ steps from $b$. Keep their original supports
and hit costs, propagating to $b$ by the same marked maps.
If $A_i,C_i$ bound the singleton and joined costs including
numerical marked sums, the stopped recurrence is
$A_i\le P_N A_{i+1}$,
$C_i\le P_N(C_{i+1}+A_{i+1}^2)$ as in (1).
This remains an absolute series estimate. At fixed $b$ the
final marked evaluation uses one joined increment or two
singletons. Projecting to the empty retained subset is a
bounded coordinate evaluation there. It gives $P_m(w)$
itself with the compulsory pair in its signed order.
This step is taken on the original linear coefficient,
before any use of positivity of a sum over lower subsets.

Consequently
$\sum_{h\ge0}|Y_h|\rho^h\le L^{-u_*/4}\exp(C_J\log^2(1+N))$
for $Y(z)=\sum_h Y_h z^h$. The zero constant term gives
the further factor $z/\rho$ on $[0,\rho]$. Now
$Y(z)/Z(z)=az\,\mathbb E_{az}\|wK_{az}\|^2$ for $z>0$.
Cancel $z$ and sum the polynomially many coordinates at $j$,
increasing the constant. This proves (2). We have used
a marked series estimate for the signed difference on its
actual supports. An arbitrary function of the completed
history does not have this property.

## 3. The full upper error

The comparison satisfies, at terminal index $J$,

$$
 \|T\|^2\le C_J(a/a_j)x^{-1+\eta},\qquad
 \|B\|^2\le aP_N,\qquad \eta=1/(4J).                                \tag{3}
$$

Use the upper comparison of
[Values §2](../overlap_adjoint_20261205/CriticalHeights/values.md).
Its squared norm starting at $u_*$ costs at most
$C_J(a/a_{u_*})(x_{u_*}/x)^{1-\eta/2}$. The cell and wave
count of Interval §4 from $u_*$ to $j$ bounds the prefix
by $C_J(a_{u_*}/a_j)(1+u_*)^p$ in squared norm.
Indeed the spacing factors telescope to that ratio and the
sum of the absolute wave majorants over the shorter interval
is bounded by the same constant plus $p\log(1+u_*)$.
No inverse of a lower product is taken. Use
$\theta(p+1)\le\eta/2$ and $x_{u_*}=O_J(1+u_*)$. The raw
bound follows by the prefix count through $N$ and the
polynomial bound on $a_j^{-1}$.

For (3) of Growth write $F,G$ for the stacks of rows $f_i,g_i$
and $F_T,G_T$ for the same numerical combinations of $T$.
Their compared operator norms are at most
$\sqrt{q x^{\zeta+\eta+o(1)}}$ by (2) of Growth and (3)
here. On the complement of $E$ the inverse norm is at
most $1/v$, since the squared massive height is
$m^2+(1-m^2)c^2\ge c^2$ for a native $0\le c\le1$.
The sum of column norms is at most $k$ times the operator
norm. Thus the compared upper matrix contributes at most
$k x^{\zeta+\eta-\gamma+o(1)}$.

For the two replacement errors use
$D_m^{-1}=1+(1-m)K_m$. The unit costs at most $aP_N$
per entry. For the other term use (2) on the changed
end, with the complementary projection by commutation.
On the right end use the paired rule
$C^{-1}g_i^T=\pm(g_i')^\dagger$, normality of $K_m$ and
the same comparison for the partner. The other end costs
at most $\sqrt a P_N$. Cauchy–Schwarz in the draw gives
a rapid error even after any of the polynomial counts.
The endpoint $c=v$ is retained in the upper estimate.
Taking the common selection proves the bound for
$\mathbb E_m R$ in Growth. Summing the main compared operator
bound over individual **entries** would have lost an
unacceptable factor $k$.
