# Squark spectra and volumes in the classical gauge families

## 1. Domain and normalization

We make the cone integrals in [Weak limits (5), (8)](sqcd_limits.md) and [Large boxes (1)](sqcd_volume.md) explicit for the four classical matter presentations. In particular the vector mass law can be sampled without computing a surface Jacobian on a constraint set. We give the constants since the same integrals occur in the **unnormalized** small-coupling partition function. These are results for the matched weak sequences of those papers, with no extension to a nonzero limiting gauge coupling.

Use the following notation, with $c\ge2$ for special unitary and orthogonal color and $c\ge1$ otherwise. The symbol $f$ counts **pairs** for unitary color, **individual** chiral columns for the other two families. The symplectic model requires even $f$. Use the metric $-2\operatorname{Re}\operatorname{tr}_{\rm def}$ and scalar volume of [Weak limits (1)–(2)](sqcd_limits.md). A finite cover with pulled-back matter and this Lie metric gives the same local cone calculation. Any change in the gauge volume and flat set in the prefactor of Weak limits is separate.

| Group | Complex dimension $n$ | Lie dimension $d$ | Matrix size $m$ | $\beta$ | $\sigma$ | $a$ |
|---|---:|---:|---:|---:|---:|---:|
| $U(c)$ | $2cf$ | $c^2$ | $c$ | 2 | 1 | $2(f-c)$ |
| $SU(c)$ | $2cf$ | $c^2-1$ | $c$ | 2 | 1 | $2(f-c)$ |
| $SO(c),O(c)$ | $cf$ | $c(c-1)/2$ | $c$ | 1 | 1 | $f-c$ |
| $USp(2c)$ | $2cf$ | $c(2c+1)$ | $2c$ | 4 | 2 | $2(f-2c)$ |

Throughout this calculation $n\ge3d$. In particular $f\ge m$ in all four rows. Write $\delta=1$ in the special unitary case only, zero otherwise. Let $s_1<\dots<s_c$ be **positive** eigenvalues, each written once, and $\Delta(s)=\prod_{i<j}(s_j-s_i)$. Only for $\delta=1$ include the real variable $b$ with $|b|<s_1$. For $U(c)$ put $b=0$. Define
$$
         L(s,b)=\Delta(s)^\beta
             \begin{cases}
               \prod_{i=1}^c(s_i^2-b^2)^{f-c},&\delta=1,\\
               \prod_{i=1}^c s_i^a,&\delta=0.
             \end{cases}                                           \tag{1}
$$
The symbols $db^\delta$ and $dz^\delta$ below mean to omit the corresponding integral entirely if $\delta=0$.

Use the regular cone $\mathcal C$ and $M$ of Weak limits. Put
$$
 \begin{split}
    d\Lambda&=\frac{d\Sigma}{\sqrt{\det M}},\qquad
    D_\beta=c+\frac{\beta c(c-1)}{2},\\
    H_{m,f}&= \frac{\pi^{mf}\,2^{-m(m-1)/2}}
              {\pi^{m(m-1)/2}\prod_{i=1}^m\Gamma(f+1-i)},\\
    E_{\beta,c,\sigma}
        &=\sigma^{D_\beta/2}(2\pi)^{(D_\beta-c)/2}
                \frac{\Gamma(\beta/2)^c}{\prod_{i=1}^c\Gamma(i\beta/2)},\\
    \mathcal K
        &=2^d(2\sqrt c)^\delta H_{m,f}^{\,1+\mathbf1_{\beta=2}}
                                               E_{\beta,c,\sigma}.
                                                                  \tag{2}
 \end{split}
$$
The volume formula for **ordered** $s$ is
$$
       \boxed{\displaystyle
       \int_{\mathcal C} G\,d\Lambda
           =\mathcal K\int L(s,b)\,
                   \mathbb E_{\rm frames}(G\mid s,b)\,d^c s\,db^\delta .}
                                                                  \tag{3}
$$
It applies to nonnegative measurable tests or to absolutely integrable ones. No extra stabilizer or orbit-volume weight belongs on the right.

Here is the conditional law of the matrices and their invariant polynomials.

* For unitary color write $P=\widetilde Q^\dagger$ and take a Haar unitary $V$ of size $c$. With $S=V\operatorname{diag}(s)V^\dagger$, put $A=S+bI$, $B=S-bI$ and
$$
    Q=A^{1/2}U,\qquad P=B^{1/2}U' .                    \tag{4}
$$
The independent $U,U'$ are uniform orthonormal complex row frames of size $c$ in $\mathbb C^f$, independent of $V$. In particular the nonzero singular values of $\widetilde Q Q$ are $\sqrt{s_i^2-b^2}$. The sums of squared absolute values of the size-$c$ minors of $Q$ and of $\widetilde Q$ are $\prod_i(s_i+b)$ and $\prod_i(s_i-b)$. For $SU(c)$ the phases of the baryons are retained by (4). For $U(c)$ the individual charged minors are not gauge singlets.
* For the orthogonal family take $S=V\operatorname{diag}(s)V^T$ with $V$ real Haar orthogonal. For the symplectic family use $S=V\operatorname{diag}(s_i I_2)V^\dagger$ with $V$ Haar compact symplectic in adjacent-pair order. In each case put $Z=S^{1/2}U$ with a uniform **complex** row frame of size $m$ in $\mathbb C^f$. The orthogonal meson $Z^T Z$ has nonzero singular values $s_i$. The symplectic meson $Z^T\mathsf J Z$ has $s_i$ twice each for the unitary symplectic form $\mathsf J$. These follow by the isometries of the row frames and the identity $V^T\mathsf J V=\mathsf J$ in the last case. For $SO(c)$, oriented minors are also available without a choice of sign sector.
* The squared norm of the scalar is $\kappa\sum_i s_i$, with $\kappa=2$ for both unitary families and for the symplectic family, and $\kappa=1$ for the orthogonal family. All the frame distributions are unchanged by a scalar weight depending only on $s,b$.

## 2. Proof of the constant

On the regular cone $d\mu\,d\mu^*=2M$ as a real map. By coarea,
$$
       d\Lambda=2^{d/2}\,\delta^{(d)}(\mu)\,d^{2n}Z                  \tag{5}
$$
in the sense of integrating on submersion charts. It is enough to compute on **positive definite** left Grams. Indeed the other regular points have area zero. At a rank defect, extend the partial row frame in the polar decomposition to a full row frame using $f\ge m$. Add $\epsilon I$ to the Gram or to both unitary Grams. This preserves the moment condition, gives full rank matrices and converges to the original point. Thus a product of the Gram determinants, real analytic on the regular level, is nonzero on a dense set. In every regular chart its zero set has measure zero by the local analytic zero-set theorem (or Taylor expansion and Fubini). The formula never uses delta integration through a nonregular stratum.

The pushforward of one complex $m$ by $f$ matrix under its left Gram $A$ is $H_{m,f}\det(A)^{f-m}\,dA_E$ with independent uniform row frame, where the Euclidean measure $dA_E$ uses the metric $\operatorname{tr} dA^2$ on Hermitian matrices. This is the Gram calculation in [Mesons section 2](mesons.md), with the factor $2^{m(m-1)/2}$ from passing from independent entries to trace volume. For a unitary pair change the two Hermitian coordinates to their average $S$ and their difference $A-B$, with determinant one in absolute value. In the orthonormal directions $\sqrt2 H_i$ of the difference the coordinates are $\sqrt2\mu_i$, since $\operatorname{tr}H_iH_j=\delta_{ij}/2$ in the defining color representation. For $SU(c)$ the remaining coordinate is $2\sqrt c\, b$. Thus the moment delta contributes $2^{d/2}(2\sqrt c)^\delta$ times the remaining measures. This is the origin of the scalar $b$ even at full rank.

In the other two cases the Hermitian space splits orthogonally into the two real eigenspaces of conjugation by the real or quaternionic structure. The minus space is $i\mathfrak g$ with the same orthonormal directions $\sqrt2 H_i$ and coordinates $\sqrt2\mu_i$. The positive space consists of real symmetric or quaternionic Hermitian matrices. Restricting to the latter in its complex representation duplicates each eigenvalue and the trace metric is twice the real quaternionic trace metric. This proves the factor $2^{d/2}$ from the delta and the determinant exponents in the table. Together with (5) the accumulated power is $2^d$.

For completeness the required spectral integration constant can be obtained by bordering a matrix. Use real dimension $\beta=1,2,4$ per field entry, and $\sigma$ times the real trace metric. At size one the constant for ordered eigenvalues is $\sqrt\sigma$. At size $c$ diagonalize the leading block with eigenvalues $\lambda_1<\dots<\lambda_{c-1}$. The last real diagonal entry $t$ has measure $\sqrt\sigma\,dt$. The last off-diagonal column in this frame has squared entry lengths $v_i$, with measures
$$
              \frac{(2\pi\sigma)^{\beta/2}}{\Gamma(\beta/2)}
                                v_i^{\beta/2-1}dv_i
$$
after direction integration. The characteristic quotient by the leading polynomial is $x-t-\sum_i v_i/(x-\lambda_i)$. In the quaternionic case remove the duplicate multiplicities, or use the block Schur complement, which is this scalar times $I_2$. The new eigenvalues satisfy
$$
       s_1<\lambda_1<s_2<\cdots<\lambda_{c-1}<s_c,\quad
       t=\sum s_j-\sum\lambda_i,\quad
       v_i=-\frac{\prod_j(\lambda_i-s_j)}
                         {\prod_{l\ne i}(\lambda_i-\lambda_l)} .
$$
The absolute Jacobian of $(t,v)$ in $s$ is $\Delta(s)/\Delta(\lambda)$. Indeed differentiate the last two formulas, factoring $v_i$ from each corresponding row. The remaining determinant has a row of ones and rows $1/(s_j-\lambda_i)$. Its absolute value is $\Delta(\lambda)\Delta(s)/\prod_{i,j}|\lambda_i-s_j|$ by polynomial interpolation, giving the claim.

Including the smaller matrix density leaves the $\lambda$ integral of $\Delta(\lambda)\prod_{i,j}|\lambda_i-s_j|^{\beta/2-1}$ on this interlacing region, times $\Delta(s)$. Change to
$$
          u_j=\frac{\prod_i(s_j-\lambda_i)}{\prod_{l\ne j}(s_j-s_l)} .
$$
These are positive and sum to one by partial fractions. Conversely $\sum_j u_j/(x-s_j)$ has exactly the required interlacing zeros. The Jacobian of the first $c-1$ of the $u_j$ with respect to $\lambda$ is $\Delta(\lambda)/\Delta(s)$ in absolute value by the same Cauchy determinant. This gives $\Delta(s)^{\beta-1}\Gamma(\beta/2)^c/\Gamma(c\beta/2)$ for the integral, by the ordinary simplex integral. Consequently the ratio of ordered spectral constants in sizes $c$ and $c-1$ is
$$
               \sqrt\sigma(2\pi\sigma)^{\beta(c-1)/2}
                                      \Gamma(\beta/2)/\Gamma(c\beta/2).
$$
This proves $E_{\beta,c,\sigma}$ in (2). Invariance gives the probability measure on the angular orbit at simple ordered spectrum. Restriction to positive Grams and the independent row-frame statement finish (3).


## 3. Vector masses

Denote the spectrum of $M$ with multiplicities by $\mathcal M(s)$. It is independent of the frames and of $b$. The following list uses each unordered pair $i<j$.

| Group | Diagonal block | Per pair |
|---|---|---|
| $U(c)$ | $2s_i$ for each $i$ | $s_i+s_j$ twice |
| $SU(c)$ | compression of $2\operatorname{diag}(s)$ to $\mathbf1^\perp$ | $s_i+s_j$ twice |
| $SO(c),O(c)$ | empty | $(s_i+s_j)/2$ once |
| $USp(2c)$ | $s_i$ three times for each $i$ | $(s_i+s_j)/2$ four times |

In fact for Hermitian color generators $H,H'$ the mass form is $\operatorname{tr} S\{H,H'\}$ for a single Gram, and $\operatorname{tr}(A+B)\{H,H'\}$ in the unitary pair. The conjugate representation gives the plus in the latter form. Apply $\operatorname{tr}H^2=1/2$ in each of the independent blocks. In particular in a symplectic diagonal block one has the three Pauli directions divided by two, and an off-diagonal quaternionic block has four real directions with equal norm on its two diagonal contributions to $H^2$. In the unitary diagonal subspace the basis would be $E_{ii}/\sqrt2$ before the trace restriction. These computations prove the table.

Write $p_j=\sum_i s_i^j$ and $P_3=\operatorname{tr} M^3$. Then
$$
 \begin{array}{ll}
     U(c)   & P_3=2c p_3+6p_1p_2,\\
     SU(c)  & P_3=2c p_3+6p_1p_2
                     -8(3p_3/c-3p_1p_2/c^2+p_1^3/c^3),\\
     SO(c),O(c)& P_3=((c-4)p_3+3p_1p_2)/8,\\
     USp(2c)& P_3=((c+2)p_3+3p_1p_2)/2 .
 \end{array}                                                       \tag{6}
$$
For $SU(c)$ insert $1-\mathbf1\mathbf1^T/c$ three times in the trace of the diagonal cube. Its compressed determinant is
$$
          \det(2\operatorname{diag}(s)|_{\mathbf1^\perp}^{\rm comp})
                      =\frac{2^{c-1}}{c}\sum_i\prod_{j\ne i}s_j .   \tag{7}
$$
This is the cofactor in the unit normal direction in an orthogonal basis adapted to the hyperplane. In particular $s_1=0$ by itself need not make a vector massless. For $SU(2)$ all three eigenvalues are $p_1$. For $USp(2)$ they are all $s_1$. The norm column in section 1 makes these two results identical in physical units under the equivalence of a pair of doublets and two individual symplectic columns.

## 4. Ratio variables at small eigenvalues

Use the top eigenvalue $R=s_c$ and
$$
        x_j=s_j/s_{j+1}\ (1\le j<c),\qquad
        y_i=\prod_{j=i}^{c-1}x_j,\quad y_c=1,\quad
        s_i=R y_i,\qquad b=R y_1 z\quad(\delta=1).
$$
Thus $0<x_j<1$, $-1<z<1$. Put $u=n-d$, and set
$$
 \begin{split}
      A_i &= i(a+1)+\beta i(i-1)/2+\delta ,\\
      B_i &=
          \begin{cases}
              i^2-\delta,&U,SU,\\
              i(i-1)/2,&SO,O,\\
              i(2i+1),&USp,
          \end{cases}
      & A_c&=u,\quad B_c=d,\\
      W(x,z)&=\prod_{i<j}(1-y_i/y_j)^\beta
                 \times
                  \begin{cases}
                    \prod_i(1-z^2 y_1^2/y_i^2)^{f-c},&\delta=1,\\
                    1,&\delta=0 .
                  \end{cases}
                                                                  \tag{8}
 \end{split}
$$
At the boundary use $y_i/y_j=x_i\cdots x_{j-1}$ for $i<j$, with an empty product equal to one. Define
$$
 \begin{array}{c|ccc}
                & C_M & \gamma & D_0(x)\\ \hline
       U(c)     & 2^c &2&1\\
       SU(c)    & 2^{c-1}/c &2&\sum_i y_1/y_i\\
       SO(c),O(c)& 2^{-c(c-1)/2} &1&1\\
       USp(2c)  & 2^{-2c(c-1)} &4&1
 \end{array}
 \qquad
       D(x)=D_0(x)\prod_{i<j}(1+y_i/y_j)^\gamma .
$$
Then
$$
 \begin{aligned}
    L\,d^c s\,db^\delta &=R^{u-1}\,dR\,
         W(x,z)\,dz^\delta \prod_{i<c} x_i^{A_i-1}\,dx_i,\\
         \det M&=C_M R^d D(x) \prod_{i<c}x_i^{B_i}.                \tag{9}
 \end{aligned}
$$
Indeed $d^c s$ has Jacobian $R^{c-1}\prod x_i^{i-1}$, and the special unitary differential adds $R y_1$. In the Vandermonde extract the larger eigenvalue of each pair. In (7) extract $\prod_{j\ge2}y_j$ instead of dividing by $y_1$. Counting the factors with indices at most $i$ gives (9). In particular $0\le W\le1$, $D\ge1$, and both are bounded continuous on the closed ratio box.

For $i<c$ all $A_i-2B_i$ are **strictly positive**. Explicitly the four expressions in table order are
$$
       i(2f-2c-i),\quad i(2f-2c-i)+3,\quad
       i(f-c+1-(i-1)/2),\quad i(2f-4c-2i-3).                       \tag{10}
$$
At $i=c$ the value is $n-3d\ge0$. For $i<c$ strict positivity follows by strict decrease of the linear factors or strict concavity with nonnegative endpoints, also for $SU(c)$. The change of variables thus exhibits integrability of the full inverse determinant weight at **every nested loss of rank** in these high and critical cases.

## 5. The three normalization formulas

Let $d\Xi=dz^\delta\prod_{i<c}dx_i$ on the ratio box. Use $F_N$ of Weak limits (1), $T(y)=P_3(y)/(16\pi^2)$, and $m_i(y)$ for the $d$ eigenvalues in section 3 at $s=y$. In the three cases the required unnormalized integrals become
$$
 \begin{aligned}
 \mathcal J_N&=\frac{\mathcal K}{C_M^2}\int
      \frac{W}{D^2} \prod_{i<c} x_i^{A_i-2B_i-1}\,
        \left(\int_0^\infty R^{n-3d-1}
                 \prod_{l=1}^d F_N(Rm_l(y))\,dR\right)d\Xi ,
                                                       && n>3d,\\
 \int_{\mathcal S_1}\frac{d\Sigma}{(\det M)^{5/2}}
     &=\frac{2\mathcal K}{C_M^2}\int
              \frac{W}{D^2}\prod_{i<c} x_i^{A_i-2B_i-1}d\Xi ,
                                                       && n=3d,\\
 \mathcal J_\infty&=\frac{\mathcal K}{3}\Gamma(u/3)\int
               W T(y)^{-u/3}\prod_{i<c} x_i^{A_i-1}d\Xi ,
                                                       && n>3d .
 \end{aligned}                                                       \tag{11}
$$
For the middle line integrate the cone over a radial shell. Its radial measure is $dr/r$ for $r=\|Z\|$, whereas (9) gives $dR/R=2\,dr/r$ at fixed angular variables. The factor two cancels the $1/2$ in Weak limits (8) when computing the leading coefficient of $\log(1/g)$. Sample on the unit section by taking $R=(\kappa\sum_i y_i)^{-1}$. The first line applies to the **fixed box after** sending $g$ to zero, with the full determinant power. For the last line, conditionally on the ratios and $z$, sample
$$
               G\sim {\rm Gamma}(u/3,\text{rate }1),\qquad
                              R=(G/T(y))^{1/3}.                      \tag{12}
$$
This is a representation of the $Z$ of Large boxes, before rescaling to $q=Z/\ell$. The function $T(y)$ has a fixed positive lower bound since $y_c=1$ and the mass form is positive and monotone in each $y_i$. In particular (12) retains a nontrivial **angular** bias $T(y)^{-u/3}$ in (11), except where the cubic is constant in the chosen shape coordinates.

One can also use (9) for the full-rank, fixed-box small-soft-mass law of [Higgs limit](higgs_limit.md) when its assumptions hold. There one uses the Gaussian radial weight and the single coarea power in (3), with the constant metric factor relating the orbit Gram to $M$. It is a different law. The formulas here for $F_N$ or $P_3$ would change that law.


## 6. Direct sampling

For the critical angular law use independent $x_i$ with beta parameters $(A_i-2B_i,1)$, and $z$ uniform if present, accepting with probability $W/D^2$. This is valid for all the equality cases in (11). For better acceptance one can include the adjacent factors $(1-x_i)^\beta$ and, for $SU(c)$, the factor $(1-z^2)^{f-c}$ in the proposal. Thus change the second beta parameters to $\beta+1$ and use $z=2v-1$ for $v\sim{\rm Beta}(f-c+1,f-c+1)$. Delete those factors from the numerator of the acceptance probability. In the critical case the independent uniform logarithm of Weak limits section 4 can then be drawn separately.

For the last line in (11) a convenient proposal uses **trace-one** eigenvalues $t_i=s_i/\sum s_j$. First sample the probability density on the ordered simplex proportional to
$$
    \Delta(t)^\beta\prod_i t_i^a .
$$
It can be drawn by the following Cholesky construction. In the real, complex or quaternionic field of dimension $\beta$, take a lower triangular matrix $L$ with independent diagonal squares distributed as $\mathrm{Gamma}(a+1+\beta(c-j)/2,1)$ in column $j$ and positive diagonal. Take independent lower off-diagonal real components $N(0,1/2)$. The eigenvalues of $LL^\dagger$, counted once and divided by their sum, have the proposed density. To prove this change variables to $LL^\dagger$ in order of increasing columns. The real Jacobian in independent entries is $\prod_j 2 L_{jj}^{1+\beta(c-j)}$. The positive matrix determinant, with one copy of each quaternionic eigenvalue, is $\prod_j L_{jj}^2$ by triangular elimination. The squared norm of $L$ in these real components including the diagonal is the sum of the eigenvalues. The spectral integration from section 2 and the trace radial change now give the claim, including non-Wishart powers in the quaternionic case.

Let $\bar t=(1/c,\ldots,1/c)$, $T_*=T(\bar t)$. On the trace-one simplex $T(t)\ge T_*>0$, since the mass trace is constant and the cube sum is minimized at equal masses, achieved at $\bar t$. Accept with probability
$$
   \left(\frac{T_*}{T(t)}\right)^{u/3}
        \times
         \begin{cases}
            c\,t_1\displaystyle\prod_{i=2}^c(1-z^2 t_1^2/t_i^2)^{f-c},
                                                       & \delta=1,\\
            1,                                         & \delta=0 .
         \end{cases}                                                   \tag{13}
$$
Use the beta law for $z$ above. Indeed the special unitary substitution $b=(\sum s_i)t_1 z$ contributes the extra $t_1$ and the $i=1$ factor was included in its proposal. Each acceptance factor is at most one. Replace $y$ by $t$ in (12) and multiply $t$ by this new radial value to get $s$. Take $b=s_1 z$. The acceptance is strictly positive almost everywhere. It can become small at large rank. No polynomial complexity bound in $c$ is claimed.

For the finite-$N$ law in (11) a simple mathematical envelope uses the same ratio proposals with $(A_i-2B_i,1)$ as at equality. There exist explicit $a_N,b_N>0$ with
$$
        \prod_l F_N(Rm_l(y))
                   \le \exp(a_N R-b_N R^2)
                   \le \exp(a_N^2/(2b_N))\,\exp(-b_N R^2/2).
$$
In fact drop the periodic denominators, use $\log(1+xX)\le xX$ at the spin grid and take $a_N=(1+2V|I_1|+2\sum_{\rm AP}X)\operatorname{tr} M(\mathbf1)$, $b_N=V I_2\,\operatorname{tr} M(0,\ldots,0,1)^2$ with the trace of the square in the last formula. The matched $I_2$ is positive. Draw $R^2$ from a gamma law of shape $(n-3d)/2$ and rate $b_N/2$ and accept with the remaining bounded density ratio. This proves a direct rejection representation. The envelope is deliberately loose at large $N$. The [implementation](squark_spectra.py) concentrates on (12)–(13) and the critical law, with separate spectral evaluation for the finite-box integrand.

For a second sampler, a global bound for the integrals at and above the threshold, and numerical checks see [A log-concave angular law](squark_ratios.md). The code uses no random walk on a gauge quotient.
