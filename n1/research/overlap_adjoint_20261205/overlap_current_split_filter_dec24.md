# Local coefficients for a current contraction, including exact kernels

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, C18,
D01.2, E10 and E13.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Continue [the original physical data](overlap_current_flow_target_dec24.md)
and [the projection (1)](overlap_current_flow_projection_dec24.md)
at **d1ca6c7edea23a2df9d70da9b1ddd895f37f9b2d**.
Use the same main **ecbd69174f58de0c81351b4601b8668d4b899e75**,
route and map. At $m=a/\sqrt\ell$ the last term of
[residue (1)](overlap_current_flow_residue_dec24.md) does
not vanish. Here take the **physical** current powers with
no compensating factor, including in higher products.
The first problem is to remove short-distance contractions
without estimating the remaining inverse by its maximum.
Keep the residual source and all the singular fields in
the same integral.

## 1. Two spectral cutoffs

Keep $0\le m\le1$ and put $M=\Gamma D_m$. This Hermitian
matrix has $M^2=m^2+(1-m^2)A^2$, with $A=\Gamma D$.
Consequently $|D|$ commutes with $M$, and the spectral
height of $|M|$ over $|D|=s$ is at least $\max(m,s)$.
Fix an even real smooth function $\chi$ valued in $[0,1]$,
one on $[-1/2,1/2]$, zero outside $(-1,1)$.
For a real even multiplier $b$ with $b(0)=1$ use
$$
         k(x)=\frac{1-b(x)}{x},\qquad k(0)=0,\qquad
                     K=k(M)\Gamma C^{-1}.                          \tag{1}
$$
This is the part taken out of the **left-source**
contraction. In field order the sign is reversed. We
use two choices, with $L=\beta\ell$,
$$
 \begin{array}{c|c|c}
            &\text{length parameter in spectral units}& b(x)\\ \hline
 \text{Taylor subtraction}
   & \tau=a^{1/5}\beta^{-1/3}
                   &\chi(x/\tau)\\
 \text{separated tests}
   & \lambda=a\sqrt{\beta}\,\ell^{3/2}
                   &e^{-x^2/\lambda^2}
                              \chi(x/(2\lambda\sqrt L)).
 \end{array}                                                        \tag{2}
$$
The second residual is zero at heights at least
$2\lambda\sqrt L=2a\beta\ell^2$. The first vanishes at
heights at least $\tau$. Both equal one at every exact
kernel vector. The second change from pure Gaussian
decay affects $k$ in supremum norm by at most
$e^{-L}/(\lambda\sqrt L)$, smaller than $C_P a^P$
for every fixed $P>0$. Here $\log(1/a)$ is bounded
above and below by positive multiples of $\beta$.

On an invertible field
$$
 D_m^{-1}C^{-1}-K=b(M)D_m^{-1}C^{-1}.
$$
Both terms are skew. Indeed $D_m^T=C D_m C^{-1}$
and $(A^2)^T=C A^2 C^{-1}$ by the circle and charge
identities. The even multiplier is a function of $A^2$
and commutes with $D_m$. At $m=0$ skewness of $K$ follows
by continuity, without using any inverse there.
The coefficient $K$ is gauge covariant on its two ends.
No change of the sea has occurred.

## 2. Finite range in the actual links

Uniformly on the entire closed gauge support there is
a real-coefficient polynomial construction with the
given complex spin and charge matrices, giving a skew
matrix $P$ of the same covariance and spin signs with
$$
 \boxed{\begin{aligned}
        \|P-K\|&\le C_B a^B\qquad\text{for every fixed }B>0,\\
        \text{link and endpoint range in sites}
             &\le
          \begin{cases}
                C a^{-1/2}&\text{first row of (2)},\\
                C\sqrt L/\lambda&\text{second row of (2)} .
          \end{cases}
 \end{aligned}}                                                      \tag{3}
$$
In particular the physical ranges are at most $C a^{1/2}$
and $C/\ell$. The bound holds with no upper limit on the
ambient period. Each output block is a sum on paths of
the indicated maximal length joining its two endpoints.
The polynomial is fixed at each cutoff and mass,
independent of all spectator fields and insertions.

First approximate $k$ on $[-1,1]$ by a polynomial in $M$.
Use the cosine series of $k(\cos\theta)$ with partial
sum through degree $n$. In the first case take
$n=\lceil a^{-1/2}\rceil$. Its derivatives of order $j$
are at most $C_j\tau^{-1-j}$ by the fixed smooth cutoff
and the gap around the singularity in $k$. Integration
by parts gives a uniform tail at most
$C_j\tau^{-1-j} n^{1-j}$ for $j>1$. Since
$n\tau\ge a^{-3/10}\beta^{-1/3}$, every required $B$
is obtained with this same $n$ by choosing $j$ in the
estimate.

In the second case use the entire function
$$
            x\int_0^{1/\lambda^2} e^{-u x^2}\,du
$$
before the negligible Gaussian tail adjustment above.
Take $n=\lceil C_1\sqrt L/\lambda\rceil$.
On the strip $|\operatorname{Im}\theta|\le\lambda\sqrt L$
one has $|\operatorname{Im}\cos\theta|\le2\lambda\sqrt L$
and $|\cos\theta|\le2$ eventually. The displayed function
is bounded by $2\lambda^{-2}e^{4L}$ there. Shifting the
Fourier integral and summing the geometric tail gives
$C\lambda^{-3}\exp(4L-n\lambda\sqrt L)$.
Take $C_1=10$. The spectral theorem transfers both
estimates to operator norm.

It matters here to truncate the **total** path length.
By [marked locality §2](marked_locality.md), use the
November sign series in $M$ to write
$$
 M=\sum_{j\ge0\ {\rm sign\ orders}} M_j,\qquad
       \|M_j\|\le C(511/512)^j,\qquad
       \text{range}(M_j)\le 2j+1 .
$$
Put the diagonal in $M_0$. The series uses inverse
reverse hops and the same thermal seam. For small
fixed $c>0$ the sum of $e^{c(2j+1)}\|M_j\|$ is at most
a fixed $C_2$. For a power $M^d$ expand in these terms
in their given order. Omit all products with
$\sum_{i\ {\rm factors}}(2j_i+1)>C_3 n$. The operator
error is at most $e^{-c C_3 n} C_2^d$. The constant term
is exact. By the recurrence $T_{d+1}=2xT_d-T_{d-1}$
for cosine polynomials, the sum of absolute monomial
coefficients of $T_d$ is at most $3^d$. Each Fourier
coefficient before that expansion is bounded by
$C/\tau$ or $C/\lambda$ on the real line. It follows
that sufficiently large fixed $C_3$ gives total error
at most $C(n+1)(\tau^{-1}+\lambda^{-1})e^{-n}$.
This truncation incurs no additional factor of $\beta$
in the range. Multiply by $\Gamma C^{-1}$ and take the
skew part by transposition on all indices, preserving
the error and the path bound. This proves (3).

## 3. Keeping the zero sector

At fixed links the complete ordered generating polynomial
before vacuum division will be denoted by $\mathcal Z$.
Include the original equation correction and any retained
normalized kernels of [the chain (1)–(3)](overlap_joint_kernel_dec24.md).
A current with counting column $v$ contributes
$a^{-3/2}v^T\lambda$. Denote this fine row by $w_i^T$
on a current tag $i$, and use $w_i^T=a^{1/2}v_i^T$
on an ordinary tag, excluding its independent noise from
$w_i$. With odd left sources $\theta_i$ in the declared
order define the quadratic
$$
         Q(K)=\sum_{\substack{i<j\ {\rm nonequation\ tags}\\
                            \text{at least one current}}}
                   \theta_i\theta_j w_i^T K w_j .
$$
For the chosen cutoff define
$$
                  \mathcal Z_{\rm low}=e^{-Q(K)}\mathcal Z .        \tag{4}
$$
This definition holds on **all** fields. When $m>0$,
after factoring out $p_m$ it keeps the exponential with
$b(M)D_m^{-1} C^{-1}$ on precisely these pairs. All
ordinary–ordinary terms, every equation contact and all
shared noise covariances remain intact. Both sides are
continuous in $m$ at zero on the original finite lattice
when kept undivided, by the finite Berezin integral and
continuity of $k$. Thus (4) also transports every saturated
coefficient. In particular if a field has four exact
kernel slots the degree-four saturated word cannot be
changed by (4) when all lower fermionic degrees vanish.
No prescription sets an inverse to zero on these fields.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
