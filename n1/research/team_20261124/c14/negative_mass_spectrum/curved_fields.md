# Curved backgrounds on which all canonical source coefficients are bounded by the vacuum

Use the same thermal Wilson lattice and physical operator $D=D_W(-t)$ as in the [source theorem](README.md). Put $\varepsilon=\max_p\|I-\operatorname{Ad}(U_p)\|$ and $V=N^4$. If
$$
 0<t\le1/2592,\qquad Vt\ge8,\qquad \varepsilon\le t/120,
$$
then the vacuum $p_{-t}(U)$ is nonzero and for every $2k$-element subset of canonical spin/color coordinates,
$$
 |p_{-t,I}(U)|\le h^k |p_{-t}(U)|,\qquad
 h=1+\frac{505}{384(1-t)}
       +\frac{60(505/384)\varepsilon}{t(1-t)}
       +\frac{4}{Vt}<4. \tag{1}
$$
Thus $M(U)=\max_I2^{-|I|}|p_{-t,I}(U)|=|p_{-t}(U)|$ on this entire curved-field domain. This pointwise result on the *original* operator applies at fixed $t$ as the volume grows. Its gauge-integrated use requires the probabilities specified below.

## Hermitian forms and the gap

The argument uses unitary shifts and elementary plaquette commutators, as in the Wilson-kernel gap method of [Hernández, Jansen and Lüscher](https://arxiv.org/abs/hep-lat/9808010). We keep a positive spatial and temporal Wilson difference form in the bound to estimate the canonical source insertions.

Put $d_i=I-T_i$, $w_i=d_i^\dagger d_i/2$, $a_i=(T_i-T_i^\dagger)/2$, $W=\sum_i w_i$ and $A=\sum_i\gamma_i a_i$. Then $D=W-t+A$, with $A$ skew-Hermitian. For distinct axes, each commutator $[T_i^{\pm1},T_j^{\pm1}]$ has norm at most $\varepsilon$. This follows by factoring off the shift around one oriented square and unitary endpoint transports. The spin seam is flat. It follows directly that $\|[a_i,a_j]\|,\|[w_i,a_j]\|,\|[d_i,w_j]\|\le\varepsilon$. Within an axis these operators commute.

In either product $D^\dagger D$ or $D D^\dagger$, the spin commutator from $-A^2$ costs at most $6\varepsilon$, and $[W,A]$ at most $12\varepsilon$. Since $-a_i^2=2w_i-w_i^2$, the remaining scalar cross terms are $\sum_{i<j}(w_i w_j+w_j w_i)$. For each pair $w_iw_j=\tfrac12 d_i^\dagger w_j d_i+\tfrac12d_i^\dagger[d_i,w_j]$. Adding the adjoint leaves a positive term and an error of norm at most $2\varepsilon$. Summing the six pairs yields, for either product,
$$
 D^\dagger D,\ D D^\dagger \ \succeq\ t^2 I+2(1-t)W-30\varepsilon I. \tag{2}
$$
The identity also holds for the auxiliary parameter $t=1$, giving $\sigma_{\min}(D_W(-1))\ge\sqrt{1-30\varepsilon}$. Shifting the original Wilson mass back to $-t$ changes the operator by $(1-t)I$. The triangle inequality gives a singular-value gap at least $t-30\varepsilon\ge t/2$.

## Diagonals of the absolute inverse

For $L=|D|$ or $|D^\dagger|$, and a unit site-supported spin/color vector $e$, set $F_e(s)=\|\mathbf1_{[0,s]}(L)e\|^2$. Equation (2) shows that every vector in this subspace has $W$ energy per squared norm at most $q=(s^2+30\varepsilon)/(2(1-t))$. The single-site Cauchy–Schwarz argument in [the profile proof, (1)](profiles.md) applies to any subspace with this form bound. With $c=505/384$ it gives
$$
 F_e(s)\le(\sqrt{c q}+V^{-1/2})^2
          \le\frac{c}{1-t}(s^2+30\varepsilon)+\frac2V .
$$
The gap and the layer-cake integral now give
$$
 \langle e,L^{-1}e\rangle
 =\int_{t/2}^\infty F_e(s)\,\frac{ds}{s^2}
 \le1+\frac{c}{1-t}+\frac{60c\varepsilon}{t(1-t)}+\frac{4}{Vt}.
$$
Here $F_e\le1$ above $s=1$. At the given thresholds the bound is at most $3/2+3c/[2(1-1/2592)]<4$. In particular a scalar inverse-gap bound of order $1/t$ is unnecessary for local rows.

For the skew Wick matrix $Y=D^{-1}C^{-1}$ use its polar factorization $Y=|Y^\dagger|^{1/2}U|Y|^{1/2}$. Its two absolute matrices are $|D|^{-1}$ and $C|D^\dagger|^{-1}C^{-1}$, respectively. The charge matrix acts unitarily on spin at each site, so both Gram diagonals for unit canonical coordinates cost at most $h$. For a $2k$-row coordinate matrix $R$, the determinant of $RYR^T$ is bounded by the product of the two exterior Gram volumes with the intervening unitary of norm one. Hadamard bounds each Gram volume by $h^k$. Taking a square root and restoring the vacuum gives (1). This proof includes left and right polar factors for a nonnormal operator.

## Remaining gauge estimate

Let $\nu_*$ be the positive comparison law in the [slice calculation](reduction.md) and let $\mathcal B=\{\varepsilon>t/120\}$. On the complement of $\mathcal B$, (1) identifies $M$ pointwise. On $\mathcal B$, the all-background theorem gives $M\le p_*$. With the original physical partition as denominator, for $Vt\ge8$ we obtain
$$
 \|\langle\,\cdot\,\rangle_{-t}\|_{\rm can\to ext}
 \le \frac{Z_{\rm abs}(-t)}{Z_{-t}}
        +\frac{Z_*}{Z_{-t}}\,\nu_*(\mathcal B). \tag{3}
$$
The modulus of the Pfaffian appears explicitly on the good set. Inferring its sign across disconnected admissible sectors requires further input. A sharp cutoff has not been inserted into the physical law. Bounding the two quantities in (3) on the interacting critical trajectory is still open. In particular, one-plaquette second moments alone do not make the maximum over a growing torus small at threshold $t/120$.
