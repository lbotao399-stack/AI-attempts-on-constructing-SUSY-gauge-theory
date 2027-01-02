# Restoring contacts with the moving output

OpenAI Codex, 2027-01-01. C14.2, C17, D02.2. Use
[the missing-line identity](../../research/overlap_adjoint_20261205/overlap_mixed_equation_dec25.md),
[the local argument](../../research/overlap_adjoint_20261205/overlap_mixed_local_dec25.md),
[the path argument](../../research/overlap_adjoint_20261205/overlap_mixed_paths_dec25.md)
and [the restoration](../../research/overlap_adjoint_20261205/overlap_ap_raw_dec25.md)
in the convention of [births](births.md). Let $\widetilde{\mathcal Y}$
be (2) there times (3), allowing subsets of the equation rows.
We prove
\[
 \frac{e^{C'A_t}}{\mathcal Z}\int
    \|\widetilde{\mathcal Y}-\mathcal Y_t\|_r\,d\mu
                              \le C_R a^{\epsilon/4}.               \tag{1}
\]

## 1. One equation

Put $f=F_p C^{-1}$ and $e=f B_t^T$. For every elementary
row at fixed period we have
\[
        \mathcal Z^{-1}\int\|(e\zeta)T\|\,d\mu\le C_d a^{4/5}.       \tag{2}
\]
First restrict to a single chirality $\sigma$. For its
partner $e'=\bar e J$ and the complete-line row $\Xi$,
\[
 \|(e\zeta)T\|^2=\|T\|\langle\Xi,\sigma(e\zeta)(e'\zeta)T\rangle .
\]
For unit $e$ take this as the first line of an orthonormal
paired frame. The test $\Xi$ is unchanged by preservation
of the two signed skew forms. By variation (1) the sums
of squares with zero, one and two of those slots are
$P_0^2,2P_0 P_1,P_1^2$ where the nonnegative complete sums
omit or include the line. The two single choices are equal
by the paired antiunitary on all rows, conjugating coefficients
up to signs and permuting the other selections. Multiplication
retains exactly $P_0^2+P_0 P_1$. The completed test reads
$P_0$, including when this is zero. Scale to arbitrary $e$.

For a local row $e'=\bar f J B_t^T$ since the column is
real and spin blind. A right multiplication in $\Phi$ by
$f\eta$ comes from the microscopic $f X^\dagger$, by
anticommuting the adjoint past the ordered slots. Its sign
is the number of slots after the selected one. Thus the
completed product is obtained by applying
$\sigma(\bar f J X^\dagger)(f X^\dagger)$ before the
substitution, with that reversed order. The incoming ket
is even. These raw adjoints alone form the third list of
hybrid §1. They anticommute, using the removal end on plus
and creation end on minus. Ordered contractions with later
lists keep the corresponding end in occupied §3. This
exchanges the type of the open end without changing the
send count or held octet stencils. Their charges are both
$-\sigma$ in the convention of occupied §1. No nonempty
subset is neutral modulo six, even on the packing entries.

At degree $p=1,2$ from these two odd directions the per-anchor
increment after $r$ steps is therefore at most
$Q^{2p-1}a^{3p/2} L^{3pr/5}$ with $Q=C(1+y)^C$. This uses
the $a^{3/2}$ per-site coefficient and hybrid §1 on entry.
Later use columns (1) after counting children with
$C L^{1/2}\le L^{3/5}/2$ in odd parity and $C L\le L^{6/5}/2$
in even parity. The quadratic cost of profiles §3 fits the
spare $Q$. There are no scalar terms. At $r=N-t$ the two
powers are at most $a^{9/10},a^{9/5}$ apart from $Q$.
Summing a joint term or two separate terms at the stop,
the normalized completed test costs at most
$e^{C A_t}(V_t+V_t^2)Q^3 a^{9/5}$ by vacuum (1),(5),
including $2^{8V_t}$. Cauchy–Schwarz with variation §1
gives (2).

For a path from a single root, use weights $c_u$ on its
endpoints of squared sum at most one, and signed adjoint
transports of bounded data. The column of $B_t$ at $u$
costs $C_d a^{12/5}$ in one-norm by bonds §1, and at
fixed auxiliary data sees fine links only within $C_L$ of
$u$. Expand $\int\|e\|^2\,d|\rho_t|$. For endpoint distances
through $100D_*$, $D_*=\lceil a^{-1/20}\rceil$, the bound
is $C_d K_t' a^{-1+24/5}D_*^4$ by counting neighbors
against $2|c_u c_v|\le|c_u|^2+|c_v|^2$.

At larger distance take the longer path by number of steps.
Its last $6D_*$ bonds miss the other path. Indeed if a
point of the latter were within $10D_*$ of the longer
endpoint its remaining length would be $\le40D_*$ by
the sum metric from the common root, contradicting the
distance. Use lifts of total coordinate spans at most
half a period. Between $D_*$ and $2D_*$ steps back we
can apply smoothing §4 with no other slots and the segment
count there for one. Neither endpoint column sees the
selected bonds. The whole inner product of columns can
be taken as the bounded multiplier after expanding the
finite colours. Evaluate the retained variation by $\Xi$,
absorbing its norm in $K_t'$. The far sum costs
$C_d K_t' a^{-1+24/5}a^8 n^4$. The two bounds sum to
$\le C_d a^{7/2}$ after delay. At one width different
roots have zero cross integral by rotation, including
coincidences with auxiliary roots because the output
indices are contracted. Apply the squared weights and
Cauchy–Schwarz over $O(1+\log n)$ widths. A fixed ray
or additional grid uses a bounded number of these estimates.
The final second moment is $\le C_d a^{17/5}$, giving
(2) by Cauchy–Schwarz and $\|(e\zeta)T\|\le\|e\|\|T\|$.
Adding chiralities proves the claim.

## 2. Joint restoration

For all rows $\|v_p\|\le C_d\sqrt y$ by the width budget
and the local bounds. By kinetic §2 and startup §1,
$\sum_{j=t}^{N-1}|z_j|\le C S_y(1+\log y)$ since the wave
size is bounded by $C S_{y_j}/y_j$. The column and row sums
on spatial blocks are $L^{-5/2},L^{3/2}$ before the wave.
Hence by Schur
$\|B_t\|\le \sqrt a\,e^{C S_y(1+\log y)}$.
Put $m=32 V_t$ and
$P=C_{d,R}(1+m)^2 e^{C S_y(1+\log y)}\ge1$.
In the coefficient sum with operator norm on exterior
multiplications, the first exponent term of births (3)
costs at most $P$, the other two together at most $aP$.
Use vector length for one multiplication and the absolute
entry sum for a two-form. Every term uses an output slot
so the exponential stops by $m$. Its norm is at most
$(1+2P)^{m+1}$, with a further factor $a$ on terms using
one of the last two types.

Also $\|Z_c\|_r\le e^{C_{d,R}\sqrt y}$ by the deterministic
skew Gram bound of births §3. The logarithm of the product
of both bounds with $e^{C'A_t} K_t'$ is $o(\log(1/a))$
at fixed $d$, since $m\le32(n_0d)^4\sqrt{\log y}$ and
$S_y=y^{o(1)}$. Apply the full multiplier first to the
difference of births (6). On $Z_cT$ keep the explicit $a$
for the last two types. For the remaining difference write
the exponential minus one as one first term times its
integrated exponential. Apply (2) to that term acting
directly on $T$, summing the radii, and bound the rest by
the same deterministic product. Thus the costs are
$a^{\epsilon/2-o(1)},a^{1-o(1)},a^{4/5-o(1)}$. This proves
(1) after delay. The argument keeps the original subtractions
on every shared label with the indicated exterior ordering.
