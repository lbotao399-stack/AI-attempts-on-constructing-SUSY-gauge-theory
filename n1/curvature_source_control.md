# Separated curvature insertions in the sourced gauge measure

This extends the [source-free time-slab estimate](time_slab_propagator.md#2-an-estimate-uniform-over-separated-tests) to the **actual gauge probability with positive local chiral mass sources**. The source-dependent separated covariance has a gauge-covariant approximation of rank at most $C N^3$, with absolute mean error at most $Ca e^{-c d/a}$. For the prescribed curvature rows the error is at most $C_{f,h,\ell}N^4a e^{-c d/a}$. A finite Pfaffian formula below also removes a common positive site-mass floor without losing a coefficient that saturates a remaining kernel. These statements hold in the original normalized compact gauge integrals; they do not assert convergence of their retained low-dimensional integrals as $N\to\infty$.

## 1. Original operators, source and normalized measure

Keep $V=N^4$, $a=\ell/N$, $3\mid N$, the original fundamental-admissible $SU(2)$ Haar measure, zero theta angles and the original Majorana orientation. Assume that $g^{-2}/\log N$ lies between fixed strictly positive constants. Use precisely the site source from [the source-determinant construction](gluino_source_determinant.md#1-separated-sources-with-every-topological-sector-retained):

$$
A=a(tP_+f_a+vP_-h_a),\qquad 0\le t,v\le m_*,\qquad 0\le f,h\le1.
$$

The only sources considered are these real scalar chiral profiles, their common positive site floors $\delta I$, and their interpolations to $0$ and $2I$ used below. They commute with chirality and preserve the original charge/quaternionic real structure. Every order bound $0\le A\le2I$ below refers to this source class. Hermitian positivity and the Majorana transpose relation alone would not suffice for the positive Pfaffian orientation. The floor is in **cell units** and is a finite-rank perturbation $\delta B^\dagger B$ of the fine operator. It is not a scalar mass on the entire fine Hilbert space. The original heat subtraction is therefore unchanged.

The symbols $B,C,D,G,L,\mathcal W,Z_N(A),\mu_N(A)$ have their existing meanings:

$$
L=\not D_f+2B^\dagger B,\qquad G=L^{-1},\qquad
D=2-4BGB^\dagger,\qquad BGB^\dagger=(2-D)/4.
$$

The same letter $C$ acts on the corresponding fine or site spin indices. It is unitary and $C^T=-C$; $G^T=CGC^{-1}$, $B^T=B^\dagger$, and $B$ intertwines $C$. All site matrices have complex dimension $12V$. In the finite-source formulas of §4, $F$ is the ordered source row map of [the finite-source mass endpoint](gluino_source_mass_endpoint.md#1-a-bordered-site-integral-for-arbitrary-continuum-tests). In the physical expressions $\gamma(F)$ of §3 it retains the original curvature meaning. No source or physical-field normalization is changed.

For $0\le A\le2I$, write the already normalized site determinant weight as

$$
p_N(A)=\left|\det_{\mathbb C}
 \frac{D+(1-D/2)A}{2}\right|^{1/2},\qquad
\mathrm d\mu_N(A)=\frac{e^{-S_g/g^2}\mathcal W(L)p_N(A)\,\mathrm dH}{Z_N(A)}.
$$

This is the relative determinant against the **fixed** $L$. The matrix $D+(1-D/2)A$ need not be $C$-skew, normal or $\gamma_5$-Hermitian. In particular no Pfaffian of $C[D+(1-D/2)A]$ is used.

For $A>0$, the fine operator $\not D_f+B^\dagger AB$ is invertible. The real part of its kernel equation gives

$$
0=\operatorname{Re}\langle\psi,(\not D_f+B^\dagger AB)\psi\rangle
 =\langle B\psi,AB\psi\rangle,
\quad B\psi=0,
\quad\not D_f\psi=0,
\quad L\psi=0.
$$

Thus $\psi=0$; its adjoint has the same argument. Ellipticity on the compact torus supplies the Fredholm inverse. For a path with $\dot A\ge0$,

$$
\begin{aligned}
\operatorname{Herm}(\not D_f+B^\dagger AB)^{-1}
 &= (\not D_f+B^\dagger AB)^{-\dagger}
       B^\dagger AB(\not D_f+B^\dagger AB)^{-1}\ge0,\\
\frac{\mathrm d}{\mathrm ds}\log\mathcal W(\not D_f+B^\dagger A B)
 &=\tfrac12\operatorname{Re}\operatorname{Tr}
       [B(\not D_f+B^\dagger AB)^{-1}B^\dagger\dot A]\ge0.
\end{aligned}
$$

The derivative is a finite-rank relative-determinant derivative with the original heat prescription. The chiral, charge-compatible real source structure gives the original positive Majorana orientation along the strictly positive paths in this class. Adding and then removing a positive site floor gives, by determinant continuity,

$$
0\le p_N(0)\le p_N(A)\le p_N(2I)=1,\qquad
Z_N(A)\ge Z_N(0)>0.                                      \tag{1.1}
$$

In particular the inverse determinant moment needed below is in the **sourced** measure:

$$
\begin{aligned}
\mathbb E_{\mu_N(A)}p_N(A)^{-1}
 &=\frac{\displaystyle\int_{p_N(A)>0}
        e^{-S_g/g^2}\mathcal W(L)\,\mathrm dH}{Z_N(A)}\\
 &\le\frac{\displaystyle\int e^{-S_g/g^2}\mathcal W(L)\,\mathrm dH}
              {Z_N(0)}
 \le e^{C_KV}.                                            \tag{1.2}
\end{aligned}
$$

The last estimate is the original gapped-weight upper bound, pure-gauge upper integral and rooted massless lower integral, as used in [the infrared source estimate](infrared_gluino_sources.md#2-suppression-at-a-fixed-cutoff-and-a-quantitative-shrinking-window) and [the time-slab proof](time_slab_propagator.md#2-an-estimate-uniform-over-separated-tests). Its constants are uniform for $0\le A\le2I$. Neither the numerator nor the denominator in the first line is replaced by its source-free expectation.

## 2. A finite-rank approximation under this sourced probability

On $p_N(A)>0$ the Woodbury formula, with all noncommuting factors in order, is

$$
\begin{aligned}
\not D_f+B^\dagger AB &= L-B^\dagger(2-A)B,\\
1-BGB^\dagger(2-A)
 &=1-\frac{2-D}{4}(2-A)\\
 &=\frac D2+\frac{2-D}{4}A
 =\frac{D+(1-D/2)A}{2},\\
(\not D_f+B^\dagger AB)^{-1}
 &=G+2GB^\dagger(2-A)[D+(1-D/2)A]^{-1}BG.          \tag{2.1}
\end{aligned}
$$

Let the two fine source regions have fixed physical distance at least $d>0$, with the second on the input side. Use exactly $R=d/a$, the capped cell-distance function $\rho$, the weight $e^{\eta\rho}$, the position projections $\mathbf1_f,\mathbf1_h$, and the subscript $\rho$ for conjugation from [the existing separated estimate](time_slab_propagator.md#2-an-estimate-uniform-over-separated-tests). The constant $\eta>0$ is fixed and sufficiently small. The gapped inverse and the two averaging maps after conjugation have uniform norm bounds. A site multiplier $A$ commutes with the weight. Consequently

$$
\begin{aligned}
[D+(1-D/2)A]_\rho
 &=2-2B_\rho G_\rho(B^\dagger)_\rho(2-A),\\
\|[D+(1-D/2)A]_\rho\|&\le M
\end{aligned}
$$

for one enlarged volume-independent $M\ge2$, uniformly for $0\le A\le2I$. The conjugation changes singular values but leaves the finite determinant exactly unchanged.

For $2\le j\le12V$, let $\sigma_j$ be the $j$-th **smallest** singular value of $[D+(1-D/2)A]_\rho$, counting complex multiplicities. Retain the operator

$$
\begin{aligned}
&2a e^{-\eta R}\,\mathbf1_fG_\rho(B^\dagger)_\rho(2-A)
[D+(1-D/2)A]_\rho^{-1}\\[-2pt]
&{}\times\mathbf1_{(0,\sigma_j)}\!\left(
 \big([D+(1-D/2)A]_\rho
       [D+(1-D/2)A]_\rho^\dagger\big)^{1/2}\right)
B_\rho G_\rho\mathbf1_h .                              \tag{2.2}
\end{aligned}
$$

The scalar $a$ is the existing unitary conversion from the cell inverse to the physical inverse. The strict spectral projection is on the **input of the inverse**. Its rank is at most $j-1$, even at a repeated singular value. It is a Borel gauge-covariant function of the matrix; no basis choice in a degenerate singular space is made. The omitted inverse has norm at most $\sigma_j^{-1}$. Omitting the direct $G$ term as well therefore costs

$$
\|\mathrm{error}\|\le Ca e^{-\eta R}(1+\sigma_j^{-1}).       \tag{2.3}
$$

The determinant gives

$$
\begin{aligned}
2^{12V}p_N(A)^2
 &=\left|\det [D+(1-D/2)A]_\rho\right|
 \le\sigma_j^j M^{12V-j},\\
\sigma_j^{-1}
 &\le M^{-1}(M/2)^{12V/j}p_N(A)^{-2/j}.                 \tag{2.4}
\end{aligned}
$$

For $1\le q\le j/2$, concavity and (1.2) give

$$
\begin{aligned}
\left(\mathbb E_{\mu_N(A)}p_N(A)^{-2q/j}\right)^{1/q}
 &\le\left(\mathbb E_{\mu_N(A)}p_N(A)^{-1}\right)^{2/j}
 \le e^{2C_KV/j},\\
\boxed{\displaystyle
\left(\mathbb E_{\mu_N(A)}\|\mathrm{error}\|^q\right)^{1/q}
 \le Ca\exp\left(-\eta d/a+\frac{C'_KV}{j}\right).}       \tag{2.5}
\end{aligned}
$$

Choose $j=\lceil2C'_KV/(\eta R)\rceil+2$. For sufficiently large $N$ it lies below $12V$, and (2.2) has rank at most $C_{d,\ell,K}N^3$, with mean error at most $Ca e^{-\eta d/(2a)}$. The same choice permits every $q\le j/2$. All these bounds are uniform for the strictly positive sources $A+\delta I\le2I$, independently of how small $\delta>0$ is. The source-dependent inverse may be badly conditioned; only the **fixed** $L^{-1}$ had a deterministic gap.

## 3. The actual curvature current and the remaining kernel issue

For the force and Clifford spectator use the original physical rows

$$
u=-\gamma(\mathrm df)\gamma(F)\eta,\qquad
v=h\gamma(F)\tau,
$$

with unit external spin polarizations $\eta,\tau$. Admissibility and the original reconstruction give

$$
\|u\|_2\,\|v\|_2\le C_{f,h,\ell}N^4.
$$

Thus, uniformly over these polarizations and every gauge insertion $|O|\le1$, replacing the physical inverse by (2.2) **in the actual law $\mu_N(A+\delta I)$** changes the signed curvature pairing by at most

$$
C_{f,h,\ell,K}N^4a e^{-\eta d/(2a)}.                    \tag{3.1}
$$

The same physical trace and Majorana factors as in [the existing current formula](temporal_supercurrent.md#1-the-spin-and-color-contraction) multiply both sides. This is an absolute estimate, so no division by a possibly vanishing signed current is needed.

For a merely semidefinite $A$, the conditional inverse on $p_N(A)>0$ does **not** by itself define every ordered source coefficient. A remaining two-dimensional kernel of one chirality can be saturated by an unbalanced two-gluino insertion, although its body weight is zero. Section 4 retains these terms and proves that the positive floor in (3.1) can be removed with controlled absolute error.

## 4. A doubled finite Pfaffian through every sourced kernel

For $2k$ ordered fine sources with row map $F$, the unnormalized coefficient, **before gauge integration**, is

$$
\boxed{\displaystyle
\frac{\mathcal W(L)}{
 \operatorname{Pf}\begin{pmatrix}0&I\\-I&0\end{pmatrix}}
\operatorname{Pf}
\begin{pmatrix}
C(2-A)&I&0\\
-I&-BGB^\dagger C^{-1}&\mathrm i BGC^{-1}F^T\\
0&-\mathrm i(BGC^{-1}F^T)^T&FGC^{-1}F^T
\end{pmatrix}.}                                           \tag{4.1}
$$

The first two blocks each have dimension $12V$; the last has dimension $2k$. The reference Pfaffian equals $(-1)^{12V(12V-1)/2}=1$. Keeping it displayed records the orientation of the doubled auxiliary rows, not a new physical normalization. The symbol $\mathrm i$ is the imaginary unit. Its placement in the **second** doubled block and its factor $\mathrm i^2=-1$ are essential.

Here is a direct check with all matrix orders. The matrix is skew because $C(2-A)$, $BGB^\dagger C^{-1}$ and $FGC^{-1}F^T$ are skew, and

$$
(BGC^{-1}F^T)^T=-FGB^\dagger C^{-1}.
$$

Initially suppose $0<A<2I$. Eliminate the first block $C(2-A)$ by a determinant-one triangular congruence. The second diagonal block becomes

$$
-BGB^\dagger C^{-1}+[C(2-A)]^{-1}
 =[(2-A)^{-1}-BGB^\dagger]C^{-1}.
$$

Its inverse is

$$
C[(2-A)^{-1}-BGB^\dagger]^{-1}
=C(2-A)[1-BGB^\dagger(2-A)]^{-1}.
$$

The final source Schur complement is therefore

$$
\begin{aligned}
FGC^{-1}F^T
&- (BGC^{-1}F^T)^T
   C(2-A)[1-BGB^\dagger(2-A)]^{-1}BGC^{-1}F^T\\
={}&FGC^{-1}F^T
 +FGB^\dagger(2-A)[1-BGB^\dagger(2-A)]^{-1}BGC^{-1}F^T\\
={}&F(\not D_f+B^\dagger AB)^{-1}C^{-1}F^T.             \tag{4.2}
\end{aligned}
$$

The determinant of the doubled body is

$$
\begin{aligned}
\det[C(2-A)]\,
\det\{[(2-A)^{-1}-BGB^\dagger]C^{-1}\}
 &=\det[1-BGB^\dagger(2-A)]\\
 &=\det\frac{D+(1-D/2)A}{2}.
\end{aligned}
$$

The chiral source restriction gives

$$
(\not D_f+B^\dagger AB)^\dagger
 =\gamma_5(\not D_f+B^\dagger AB)\gamma_5,\qquad
L^\dagger=\gamma_5L\gamma_5.
$$

In particular the finite relative determinant is real:

$$
\begin{aligned}
\overline{\det[1-BGB^\dagger(2-A)]}
 &=\det[1-(2-A)BG^\dagger B^\dagger]\\
 &=\det[1-(2-A)\gamma_5BGB^\dagger\gamma_5]\\
 &=\det[1-(2-A)BGB^\dagger]\\
 &=\det[1-BGB^\dagger(2-A)].
\end{aligned}
$$

The middle equality uses $[A,\gamma_5]=0$, and the last uses the finite determinant identity. At $A=2I$ this determinant and the doubled-body Pfaffian divided by the reference both equal one. Along the strictly positive sources in §1 the determinant cannot vanish, so it remains positive. The continuous doubled Pfaffian squares to it and consequently remains its positive square root $p_N(A)$. Equations (4.2) and this identity prove that (4.1) equals the original weight times the ordered Wick Pfaffian when the physical inverse exists.

Every entry of (4.1) uses only the uniformly invertible $L$ and is affine in $A$. Its Pfaffian is a finite polynomial in $A$, so (4.1) extends coefficientwise through $A=0$, $2-A$ singular and every sourced physical kernel. Adding $\delta I$ and taking $\delta\downarrow0$ agrees with the original Berezin coefficient and includes zero-mode saturation. No value is assigned to an inverse at a kernel.

**Exact kernel control.** The replay uses a four-component quaternionic matrix model, explicitly not a gauge-field integral. Put

$$
C=\operatorname{diag}\left(
\begin{pmatrix}0&1\\-1&0\end{pmatrix},
-\begin{pmatrix}0&1\\-1&0\end{pmatrix}\right),\qquad
\not D_f=0,\quad B=I,\quad
A=\operatorname{diag}(1/3,1/3,0,0).
$$

For the ordered source rows selecting coordinates $3,4$, the body at $A+\delta I$ and its Wick Pfaffian are respectively

$$
\frac{(1/3+\delta)\delta}{4},\qquad\frac1\delta.
$$

Their product is $(1/3+\delta)/4$, whose value at zero is $1/12$. The body at zero is zero, and (4.1) gives $1/12$ directly. A mixed-chirality pair selecting coordinates $1,3$ has zero coefficient instead. This control isolates the semidefinite-source kernel issue; it does not claim that this four-component model supplies the original $SU(2)$ index or the full Haar law.

**The source reality restriction is necessary.** With the same charge matrix in this finite model, take

$$
\not D_f=\begin{pmatrix}0&I_2\\-I_2&0\end{pmatrix},\qquad
A=I_4+\frac{\mathrm i}{2}\not D_f.
$$

This $A$ is Hermitian with eigenvalues $1/2,3/2$, each twice, and satisfies $A^TC=CA$. It fails to commute with chirality. Its original oriented Pfaffian ratio is

$$
\frac{\operatorname{Pf}[C(\not D_f+A)]}
     {\operatorname{Pf}[C(\not D_f+2I)]}
=\frac7{20}+\frac{\mathrm i}{5},
$$

which is not a probability weight. Taking its modulus would not give the original ordered Grassmann coefficient. This matrix is excluded by §1, and the replay checks that exclusion rather than extending positivity to all Hermitian Majorana-compatible sources.

## 5. Removing the floor before the normalized source comparison

Let $M\ge1$ bound the original $\|G\|$, with $\|B\|\le1$, and take $0\le A\le I$, $0\le\delta\le1$. For a fixed finite ordered source list, scale only the appended rows and columns of (4.1) by $1/\max(1,\|F\|)$ when estimating its norm. Its Pfaffian is then multiplied by $\max(1,\|F\|)^{-2k}$; restoring that factor keeps the original coefficient unchanged.

The operator norms of its blocks are bounded by the entries of the scalar symmetric matrix

$$
\begin{pmatrix}
2&1&0\\
1&M&M\\
0&M&M
\end{pmatrix},
$$

whose largest row sum is at most $3M$. Replacing $A$ by $A+\delta I$ changes only the upper left block by $-\delta C$, of norm $\delta$. The matrix has $12V+k$ skew pairs. The [inverse-free Pfaffian difference inequality](quantum_solver_certificates.md#2-a-pfaffian-error-bound-with-no-inverse-of-the-matrix) therefore yields, for the Pfaffian ratio in (4.1) before multiplication by $\mathcal W(L)$,

$$
\begin{aligned}
\big|\text{coefficient at }A+\delta I-
        \text{coefficient at }A\big|
 &\le\delta\max(1,\|F\|)^{2k}
       (12V+k)(4M)^{12V+k-1},\\
\big|\text{coefficient at }A\big|
 &\le\max(1,\|F\|)^{2k}(3M)^{12V+k}.                 \tag{5.1}
\end{aligned}
$$

The body satisfies the same inequalities with $k=0$. These are bounds on **unnormalized polynomials**, valid even when the corresponding body is zero. Multiplication by $\mathcal W(L)$, integration with $e^{-S_g/g^2}\mathrm dH$, and (1.2) turn each bound divided by $Z_N(A)$ into the same bound times at most $e^{C_KV}$.

Use the original bracket notation for the normalized ordered insertion, now with the site source $A$. Its numerator is the gauge integral of (4.1), including the displayed $\mathcal W(L)$, multiplied by the bounded gauge insertion $O$. Dividing by the actual partition functions gives exactly

$$
\begin{aligned}
\langle O(F\lambda)_1\cdots(F\lambda)_{2k}\rangle_{g,A+\delta I}
-\langle O(F\lambda)_1\cdots(F\lambda)_{2k}\rangle_{g,A}
={}&\frac{\displaystyle\int e^{-S_g/g^2}O
 [\text{(4.1) at }A+\delta I-\text{(4.1) at }A]\,\mathrm dH}
 {Z_N(A+\delta I)}\\
&+\langle O(F\lambda)_1\cdots(F\lambda)_{2k}\rangle_{g,A}
 \frac{Z_N(A)-Z_N(A+\delta I)}{Z_N(A+\delta I)}.          \tag{5.2}
\end{aligned}
$$

Use (5.1) on the first numerator, on the source coefficient in the second line, and with $k=0$ on its partition difference. Use $Z_N(A+\delta I)\ge Z_N(A)\ge Z_N(0)$ for the denominators. For every fixed $k$ and source list with $\|F\|\le N^c$ for fixed $c$, this proves

$$
\boxed{\displaystyle
\sup_{|O|\le1}
\left|\langle O(F\lambda)_1\cdots(F\lambda)_{2k}\rangle_{g,A+\delta I}
      -\langle O(F\lambda)_1\cdots(F\lambda)_{2k}\rangle_{g,A}\right|
\le\delta e^{C_{K,F}V}.}                               \tag{5.3}
$$

The physical factor $a^k$ for $k$ covariances is restored as in the original finite-source theorem and is absorbed in the displayed polynomial source bound. A polynomial number of terms with polynomially bounded prefactors obeys the same exponential envelope. The bound is uniform over the allowed nonnegative source profiles and strengths.

Take the explicit floor $\delta=N^{-V}$. For sufficiently large $N$, its contribution in (5.3) is at most $N^{-V/2}$. Combining this with (3.1) gives an approximation to the **complete original normalized curvature coefficient at the semidefinite source $A$**, including all saturated sectors, with error

$$
\boxed{\displaystyle
C_{f,h,\ell,K}N^4a e^{-\eta d/(2a)}
   +N^{-V}e^{C_{K,F}V}.}                               \tag{5.4}
$$

The approximation evaluates the rank-$\le C_{d,\ell,K}N^3$ covariance (2.2) in the actual positive law $\mu_N(A+N^{-V}I)$. The choice of its singular vectors is field dependent. The proof does not take a limit of an arbitrarily selected singular basis as the floor vanishes.

## 6. Scope and exact replay

The preceding theorem transfers the spatial separation estimate from the source-free probability to the actual positive mass-source probability, and transfers its absolute curvature-current error through every semidefinite-source kernel. It differs from the existing $C N^4/\log N$ [energy filter for the source deformation](gluino_source_determinant.md): (2.2) approximates the separated **sourced physical covariance** with a spatial rank of order $N^3$. It also differs from removing a scalar fine mass: the finite site floor leaves the fixed gapped heat factor untouched.

The construction is a finite-site formula plus the existing gapped continuum solves; their residuals can be certified with [the original solver certificates](quantum_solver_certificates.md). It does not provide a polynomial-cost sampler for the full gauge measure, explicit numerical values for the analytic locality constants, a deterministic physical spectral gap, uniform control as the separation tends to zero, or a continuum Ward identity for the retained integrals. In particular (5.4) is a controlled reduction of an actual current coefficient, not a proof of four-dimensional interacting supersymmetric Yang–Mills existence.

Run `python n1/curvature_source_control.py`. The exact rational replay checks the ordered Woodbury identity for noncommuting chiral sources, the skew doubled formula for every even source minor of a quaternionic model, its phase and block placement, the excluded positive nonchiral source, the zero-body saturated source, floor continuity and a quantitative polynomial error certificate. It also checks a covariant left-singular projection with exact repeated singular values, and a finite positive two-field control measure in which the sourced and source-free expectations differ. These finite models check algebra and negative controls; the normalized full-Haar conclusions are the analytic estimates (1.2), (2.5), (5.3) and (5.4).
