# The remaining Wilson mass window on the original gauge integral

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18 at B08, D01 and D02. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **0f5e9b52f496bce4b2857d8d1adfb1f4e71025e3**.

## 1. All spin signs at a common bare mass

Use [signed (1)–(3), (8)](wilson_orbit_signed_dec22.md). On the
entire closed interval (1) there, for any two signs $\eta,\xi$
differing on one axis,
$$
 \boxed{\displaystyle
 \frac{1}{Z_\xi}\int|p_\eta-p_\xi|\,d\mu_{\rm g}
       \le C N^3(1+b+d/4)^{-N}.}                                    \tag{1}
$$
In fact apply [moving exclusion §4](wilson_moving_exclusion_dec15.md)
on that axis with $q=(1+b+d/4)^{-N}$. Distributing the seam modulus
over the $N$ bonds perturbs the zero-tilt operator by at most
$b+d/4$ for $q\le|w|\le q^{-1}$, by the complementary spin
projections. The unit phase is already allowed by signed §4 and
the shift commutes with the diagonal similarity. Thus the shifted
inverse exists on this whole annulus. The two real signs have
positive shifted ratios. Charge transpose gives the reciprocal
determinant, with at most $6N^3$ root pairs by the oriented hopping
rank. Here $N^3 q\to0$ since $Nd/\log N\to\infty$.
The projected trace estimate of signed §4 bounds the determinant of
shift removal throughout the annulus and the removal disk of radius
two by $\exp(M_*)$ with $M_*=C g^2\epsilon^{-2}n_S$. The Laurent
coefficient and one-divisor estimates in the cited §4 consequently
give the fieldwise bound
$$
            |p_\eta-p_\xi|\le C N^3 q e^{5 M_*/2}p_{\xi,S}
                           \quad\text{on }\Omega_S.
$$
The comparison in signed (8) pays this cost, including at zeros of
either unshifted polynomial. Adding the good set proves (1).

## 2. The two endpoints

Let $Z_1$ be thermal time and periodic space, $Z_2$ with one
additional antiperiodic spatial direction and $Z_4$ with all four
signs antiperiodic. For $|m|\le1/2592$ and all sufficiently large
periods in the coupling range of signed §1, outside
$$
 \boxed{\displaystyle
 -\alpha_* g^2-\beta^{-1/10^9}g^2<m<
             -\alpha_*g^2+(C_*+1)g^{2+4/29}}                          \tag{2}
$$
we have
$$
 0\le1-Z_\eta/Z_4\le e^{-c N g^{2+4/29}},\qquad
 0\le\log(Z_2/Z_1)\le 2e^{-c N g^{2+4/29}}.                          \tag{3}
$$
For negative mass on the upper side telescope (1) along at most
four signs. Since $b+d/4\ge d/4$ and tends to zero uniformly,
$\log(1+b+d/4)\ge d/8$ eventually, and the polynomial factor is
absorbed. For nonnegative mass and the full lower side use
[moving endpoint §1](wilson_moving_endpoint_dec21.md) at
**61755a92a16870e81d197af36a7091dba13e9993**. Its old bound implies
the displayed rate there since $g^{2+2/17}\ge g^{2+4/29}$.
The lower side keeps its faster exponent $N\beta^{-1/10^9}g^2/2$.
The inequalities in the opposite direction use the same positive
transfer and parity trace as in the cited proof. In particular the
hypothesis on $Z_1$ in [moving terminal (1)](wilson_moving_terminal_dec21.md)
holds. All terminal estimates (2)–(8) there thus hold with the
physical divisor $Z_1$ throughout this closed complement.

## 3. The physical readings

For $3\mid N$, $\beta=4\log N$, $t=N/3$ retain the original point
probe, spatial sink, both clover placements, centered time difference
and both independent integrations defining $P_t,\widehat\delta_t$
in moving endpoint §2. Then
$$
 \boxed{\displaystyle
 \frac{\max(N^9|\widehat\delta_t|,N^{10}|P_t|)}{Z_1^2g^4}
       >e^{-c' N g^{2+4/29}}\quad\Longrightarrow\quad\text{(2)}.}     \tag{4}
$$
For negative mass on the upper side use the second inequality of
signed (3) at $\tau=1$. Each reading has two point rows at distance
at least $t-2$ and bounded clovers. The finitely many spin and
placement coefficients, spatial sums and inverse powers of $g$
cost in total at most a fixed power of $N$. The left side before
comparison with the exponential is therefore bounded by
$$
              N^p e^{-2(b+d/2)(t-2)}\le e^{-c' N g^{2+4/29}}
$$
for some fixed $p$ and sufficiently small $c'>0$. For the remaining
outside masses the old moving endpoint (3) suffices.

For at least half the length of
$$
     (C_*+1)g^{2+4/29}\le m+\alpha_*g^2
                               \le(C_*+2)g^{2+4/29},
$$
the determinant is nonzero and all four logarithmic costs in
[Ward windows (2)](wilson_ward_windows_dec20.md) are at most
$C N^4\beta^{-1/500}$. Indeed this interval lies in its stipulated
disk eventually and has length greater than $N^{-1}$. Equation
(4) bounds the two magnitudes from above there. It supplies no
bound tending to zero on $N|P_t/\widehat\delta_t|$. A regular
tuning mass, signed normalized sources throughout (2), the physical
soft-mass identification and the interacting limit remain open.
The earlier [scalar selection (12)](wilson_ward_kinetic_selection_dec22.md)
still requires its two signed insertion terms at the chosen masses.
