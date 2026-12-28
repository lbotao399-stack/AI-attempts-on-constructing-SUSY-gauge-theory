# A pointwise bound without choosing a smooth zero frame

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator. OpenAI Codex GPT-6 /root.
Adjoint overlap after D08, D09 and F05. Magnetic reference for U14–U17.
Input main **bfb7a921d0057696512c8b93a2c8dcc48c003eb8**.

Use [Transfer (1)–(4), (13)](overlap_magnetic_transfer_dec28.md).
Here is a direct proof of the size bound in
[Band (7)](../mass_gap_20261227/gap_twisted_band_dec27.md).
It needs neither Transfer §5 nor any control of derivatives of
a rough patch link.

## 1. Localized right side

Let $u$ be a unit vector of $E$ on the perturbed patch.
Localize by a fixed chart cutoff $\chi$, and choose another cutoff
$\zeta$ identically one on a fixed neighborhood of its support.
Use periodic free grids in that chart, with unused sites set to zero.
The following estimate holds for each such nested pair:
$$
 D^0(\chi u)=n^{-1} B(\zeta u)+e,\qquad \|e\|\le C_L n^{-2}.            \tag{1}
$$
Here $B$ is a sum of free translations by $z$ followed on the
left by matrix multipliers with bounded derivative sums through
order two in physical unit coordinates. To see this, subtract
$\chi D_F u=0$ and use the transported comparison of Transfer §1.
Inside the sum with left factor $D^0(z)$, the first-order
multiplier at $y=o/n$ acting on a column $v$ at $o+z$ is
$$
 z^\mu\big((\partial_\mu\chi)(y)v+i\chi(y)[A_\mu(y),v]\big).
$$
Indeed the two terms before expansion are $\chi((o+z)/n)v$
and minus $\chi(o/n)$ times the transport of $v$ back to $o$.
Use a fixed smooth extension of the local connection across the
cutoff support. Paths longer than the chart buffer have exponentially
small tails with every fixed moment. The rest of the Taylor
expansion costs at most $C n^{-2}$ by the second moment in each
absolute row and column. The remaining projection and link errors
have norm at most $C_L n^{-2}$. In (1) the smooth coefficient
derivatives are bounded independently of $L$ and the whole
undifferentiated rough error is in $e$.

Write $\Delta_i$ for the forward difference in lattice direction
$i$ with no spacing factor. A multiplier $b$ times a translated
column $v$ satisfies
$$
 \Delta_i(bv)=(\Delta_i b)v(\cdot+e_i)+b\Delta_i v ,
$$
where $e_i$ is the unit step. For each of the coefficient sums
in $B$, first and second multiplier differences cost $C/n$ and
$C/n^2$. By Transfer (4) every fixed cutoff of $u$ has first
differences bounded by $C/n$. Thus (1) implies
$$
 \|D^0\Delta_i(\chi u)\|\le
  n^{-1} C(\|\Delta_i(\zeta u)\|+n^{-1})+2\|e\|\le C_L n^{-2}.
$$
We used commutation of the **free** operator with translations
and $\|\Delta_i e\|\le2\|e\|$. By Transfer (2),
$\|\Delta_j\Delta_i(\chi u)\|\le C_L n^{-2}$ for every $i,j$.
Apply this last result to $\zeta$ using a still larger fixed
cutoff. For $w=n^{-1}B(\zeta u)$ the product rule twice gives
$$
       \sum_{\substack{i,j=1,\ldots,4\\\mathrm{lattice\ axes}}}
                     \|\Delta_i\Delta_j w\|^2\le C_L n^{-6}.          \tag{2}
$$
This step requires no third difference of a zero column.

## 2. Inverse on nonconstant modes

For the free periodic grid use exactly the
[finite Fourier transform](../mass_gap_native_free_gradient_20261228/NativeFourierParseval947.lean),
unscaled in the forward direction and with $n^{-4}$ in the inverse.
For frequency $k\in(\mathbb Z/n)^4$ write $\widehat v(k)$
for this transform. At the centered representative put
$$
 \sigma(k)^2=
  \sum_{\substack{i=1,\ldots,4\\\mathrm{lattice\ axes}}}
               4\sin^2(\pi k_i/n).
$$
For $j=\max_i |k_i|\ge1$ we have $\sigma(k)\ge4j/n$.
The number of such $k$ at fixed $j$ is at most
$(2j+1)^4-(2j-1)^4=64j^3+16j\le80j^3$, also at an even endpoint.
In particular
$$
 \begin{aligned}
  \sum_{\substack{k\ne0\\\mathrm{grid\ frequencies}}}\sigma(k)^{-2}
       &\le5n^4,\\
  \sum_{\substack{k\ne0\\\mathrm{grid\ frequencies}}}\sigma(k)^{-6}
       &\le\frac{80n^6}{4^6}
              \sum_{\substack{1\le j\le n\\\mathrm{shells}}}j^{-3}
         \le\frac5{128}n^6 .
 \end{aligned}                                                       \tag{3}
$$
The second sum uses $j^{-3}\le2(1/j-1/(j+1))$.
See [inverse_energy_sum](../mass_gap_native_sup_pair_20261228/ActualNativeInverseSum.lean)
and [inverse_sixth](MagneticGrid/SixthMoment.lean).

Let $K$ be the positive constant of the **squared** conical
estimate in
[smoothBandGradient_uniform](../mass_gap_native_smooth_band_gradient_20261228/NativeActualSmoothBand947.lean).
For $D^0v=w+e$ we have, at $k\ne0$,
$$
 \|\widehat v(k)\|\le\sqrt K
      \left(\sigma(k)^{-3}\sigma(k)^2\|\widehat w(k)\|
                          +\sigma(k)^{-1}\|\widehat e(k)\|\right).
$$
The zero frequency contributes at most $n^2\|v\|$ before the
inverse factor. Apply Cauchy–Schwarz to each of the two sums.
The squared norms of $\sigma^2\widehat w$ and $\widehat e$ are
$n^4$ times the squared second-difference sum in (2) and
$n^4\|e\|^2$ respectively by Parseval. Squaring the sum of the
three bounds gives
$$
 n^4\|v(o)\|^2
 \le 3\|v\|^2+
 \frac{15}{128}K n^6
    \sum_{\substack{i,j=1,\ldots,4\\\mathrm{lattice\ axes}}}
           \|\Delta_i\Delta_j w\|^2
       + 15K n^4\|e\|^2 .                                            \tag{4}
$$
This is [point_estimate](MagneticGrid/PointEstimate.lean) on each
actual four-spin row for every odd width $M=2m+1$. Summing over
the three orthonormal colors gives exactly (4) on the full fiber.
For $v=\chi u$ use (1)–(2) and a finite choice of cutoffs equal
to one on a cover. This proves
$$
                 \|u\|_\infty\le C_L n^{-2}
                     \quad(u\in E,\ \|u\|=1).                        \tag{5}
$$

## 3. The complementary estimate before choosing the letter weight

On a unit vector perpendicular to $E$, use only the first bound in
(3). Separating the zero frequency and taking Cauchy–Schwarz with
$\sigma(k)^{-1}$ on the others gives for each localized column
$$
 \|\chi u\|_\infty^2\le2n^{-4}\|\chi u\|^2+
  10\sum_{\substack{i=1,\ldots,4\\\mathrm{lattice\ axes}}}
                 \|\Delta_i(\chi u)\|^2 .
$$
This is also [native_sup_raw](../mass_gap_native_sup_pair_20261228/ActualNativeUniformSup.lean).
Now use Transfer (4), (13) to obtain
$\|u\|_\infty\le C\|D_Fu\|$. Here $C$ is independent of $L$,
unlike the allowed constant in (5).

Let $X$ denote the minus part of the inverse of $P_+$ from
$\operatorname{ran} F$ to plus perpendicular to $E$, extended by
zero on $E$ and on minus as in Band §4. In the decomposition plus
perpendicular to $E$ and minus, $\operatorname{ran}F$ is exactly
the graph of $X$. Orthogonal projection onto its graph gives the
diagonal blocks $(1+X^*X)^{-1}$ and $X(1+X^*X)^{-1}X^*$.
The diagonal blocks of $D_F^*D_F$ there are therefore
$(1+X^*X)^{-1}$ and $(1+XX^*)^{-1}$. On $E$ take the reduced inverse
to be zero. By the preceding sup estimate the inverse of
$|D_F|=(D_F^*D_F)^{1/2}$ maps $\ell^2$ to $\ell^\infty$ with norm
at most $C$. Its adjoint maps $\ell^1$ to $\ell^2$ with the same
bound. The two block identities give
$$
              \|Xe\|+\|X^*e\|\le C                                  \tag{6}
$$
for every unit site, spin, color coordinate $e$, after enlarging
$C$. In particular the letter weight of Band §5 can be fixed
before the final delay in the coupling parameter. For each ordered
word, four missing columns cost $C_L n^{-8}$ by (5). Their other
slots have the independent bound in Band (10) by (6) and the
absolute bounds of $H$. These constants have different uses.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
