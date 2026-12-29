# The escaping meson and baryon distributions of SQCD

This computes the scalar integral in [the all-flavor theorem (2)](higgs_limit.md#1-result). In particular the scalar observables in the escape are explicit. Work with $SU(N)$, $N\ge2$, $f\ge1$ fundamental pairs, at a **fixed** finite lattice with $V$ sites, real mass squared $t\downarrow0$ and zero superpotential. Use the complete Yukawa regulator of [regulator (8)](regulator.md). The conclusion is a law at infinity for this regulator. It is not the continuum quantum moduli space.

Set $Q,P=\widetilde Q^\dagger$ to be the two $N$ by $f$ matrices of the **rescaled** constant squark $z$ of [the limit](higgs_limit.md). Thus the finite observables giving $P^\dagger Q$ are $t\widetilde Q_x Q_x$ at any site. Baryon minors are multiplied by $t^{N/2}$. The complexification basis used to pass to the pair is unitary. Conjugating the dual column preserves real Lebesgue measure. Put
$$
  A=QQ^\dagger,\quad B=PP^\dagger,\quad
  A-B=c I_N,\qquad
  I_{N,f}(V)=\int_{\mathcal C_*} e^{-V\|z\|^2}\,\frac{d\Sigma(z)}{D_z}.        \tag{1}
$$
The subgroup term of (2) there is independent of $z$ up to conjugation and hence independent for gauge-invariant link spectators. The answers below therefore multiply those link readings. They concern continuous scalar tests of polynomial growth, by the same estimate as for polynomial insertions there.

## 1. Fewer flavors than colors

For $f<N$ one has
$$
           I_{N,f}(V)=\frac{\operatorname{vol} SU(N)}
                                {\operatorname{vol} SU(N-f)}
                         \left(\frac{\pi}{2V}\right)^{f^2}.                   \tag{2}
$$
Write $M=P^\dagger Q$ and let $s_1,\ldots,s_f$ be its singular values. Its probability density with respect to complex matrix Lebesgue measure is
$$
       \left(\frac{2V}{\pi}\right)^{f^2}
            \frac{e^{-2V\sum_i s_i}}{\prod_{i,j}(s_i+s_j)} .                  \tag{3}
$$
Equivalently the **singular values** have the law of the eigenvalues of $ZZ^\dagger/(2V)$ for a square $f$ by $f$ complex matrix of independent entries with density $\pi^{-1} e^{-|z|^2}$. Left and right singular frames can be sampled by independent Haar unitaries, with the usual phase redundancy. For $f=1$ the radius of the complex meson is exponential of rate $2V$ and its phase is uniform.

**Proof.** Each of $A,B$ has a kernel, so testing (1) on the two kernels gives $c=0$. On the maximal-rank locus the common range has dimension $f$, by (3) of the limit theorem. There $P=QU$ for a unitary $U$ and $M=U^\dagger Q^\dagger Q$. Polar decomposition of an arbitrary invertible $M$ thus recovers both $U$ and $Q^\dagger Q$. Two resulting choices of $Q$ differ by an isometry of frames, which extends to a special unitary matrix by adjusting the unused complement. Hence $M$ parametrizes the regular quotient, with no finite multiplicity.

For the measure, the orbit directions have volume factor $D_z$ relative to the metric on $SU(N)/SU(N-f)$. This cancels the denominator in (1). The orthogonal complement inside the moment surface is exactly the complex normal $N_z$ of the limit theorem. In holomorphic coordinates $(Q,\widetilde Q)$ the meson map has derivative
$$
         F(\delta Q,\delta\widetilde Q)=\widetilde Q\,\delta Q+
                                         \delta\widetilde Q\,Q,\qquad
         FF^\dagger Y=P^\dagger P Y+Y Q^\dagger Q .
$$
Its kernel contains $T_z+iT_z$ by invariance and complex linearity. Since $FF^\dagger$ is positive definite, dimensions give equality. Both Gram matrices have eigenvalues $s_i$. The real volume multiplier of $F$ on its complex horizontal space is $\det_{\mathbb C}(FF^\dagger)=\prod_{i,j}(s_i+s_j)$. This follows also by squaring each complex singular value for the real Jacobian. The trace of $A+B$ is $2\sum_i s_i$. The ordinary change of variables along the orbit and then onto $M$ gives (3) up to normalization.

For a square complex matrix, write $x_i=s_i^2$. Its singular-value measure has density proportional to $\prod_{i<j}(x_i-x_j)^2\prod_i dx_i$ with the invariant angular measures. To check this directly at a positive diagonal matrix differentiate $M=L\,\mathrm{diag}(s)\,R^\dagger$. The diagonal phases give factors $s_i$ and the two complex infinitesimal rotations in each $ij$ plane have real determinant $(s_i^2-s_j^2)^2$. The repeated-root and zero loci have zero Lebesgue measure. The denominator of (3) is
$$
                      \prod_i 2s_i\prod_{i<j}(s_i+s_j)^2 .
$$
It cancels the Jacobian from $dx_i=2s_i ds_i$ and exactly the plus factors in the squared Vandermonde. The same angular constant remains as for the Gaussian integral in the $x_i$, now with $x_i$ replaced by $s_i$. That integral is $\pi^{f^2}$ at unit rate. Scaling gives $(\pi/(2V))^{f^2}$, proving (2)–(3) and the claimed law. No assumption that the metric on mesons is flat has been made.

For example the limiting moments include
$$
  \mathbb E\,\operatorname{tr}\sqrt{M^\dagger M}=\frac{f^2}{2V},
  \qquad
  \mathbb E|\det M|^j=(2V)^{-fj}\prod_{i=1}^f\frac{\Gamma(i+j)}{\Gamma(i)}
        \quad(j\ge0).                                                       \tag{4}
$$
The first follows by counting the Gaussian entries. For the second orthogonalize the independent Gaussian columns. Conditional on the preceding columns the next perpendicular squared length is Gamma of unit rate and shape equal to the remaining complex dimension. The conditional law does not depend on the preceding vectors. Multiply these lengths and take moments.

## 2. At least as many flavors as colors

Here $k=N^2-1$ and $m=2Nf-N^2+1$. Put $a=f-N$. In this section $dB=\prod_i dB_{ii}\prod_{i<j}d\operatorname{Re} B_{ij}\,d\operatorname{Im} B_{ij}$ for a Hermitian matrix. Define
$$
 \Gamma_N(u)=\pi^{N(N-1)/2}\prod_{i=1}^N\Gamma(u-i+1),\qquad
 J_N=2^{(N-1)/2}\sqrt N .
$$
Then
$$
\begin{aligned}
 I_{N,f}(V)
 &=2^{k+1} J_N\left(\frac{\pi^{Nf}}{\Gamma_N(f)}\right)^2
              \int_0^\infty e^{-VNc} P_a(c)\,dc,\\
 P_a(c)&=\int_{B>0} e^{-2V\operatorname{tr}B}
                        \det(B)^a\det(B+cI)^a\,dB .                          \tag{5}
\end{aligned}
$$
The factor of two in front includes both signs of $c$. To sample the limiting scalar invariants, take a fair sign and draw the positive $c,B$ of (5) with the indicated density. Set $A=B+cI$, interchanging $A,B$ for the negative sign. Conditional on the two matrices take independent uniform row frames $U,U'$ in $\mathbb C^f$ of length $N$ and set $Q=A^{1/2}U,\ P=B^{1/2}U'$. Thus all minors, including their phases, can be read. In particular
$$
 \sum_{|I|=N}|\det Q_I|^2=\det A,\qquad
 \sum_{|I|=N}|\det P_I|^2=\det B .
$$
The nonzero singular values of the meson are $\sqrt{\lambda_i(\lambda_i+|c|)}$, where the $\lambda_i$ are the eigenvalues of the smaller Hermitian matrix. At **$f=N$**, $VN|c|$ is a unit exponential independent of that smaller matrix, which is a square complex Wishart matrix at rate $2V$. The trace radial variable is the sum of this exponential and an independent Gamma of shape $N^2$ and rate one. The extra exponential is missed by setting the D equation to $A=B$ for special unitary color.

**Proof.** At full orbit rank the derivative of the moment is onto the entire gauge algebra. By the Gaussian approximation in (4) of the limit theorem, $I_{N,f}$ is $2^k$ times integration with $\delta^{(k)}(\mu)$ against the original flat scalar measure and Gaussian. The lemma there rules out a singular contribution. Push each rectangular matrix forward to its left Gram. The Jacobian for $Q$ is
$$
            \frac{\pi^{Nf}}{\Gamma_N(f)}\det(A)^{f-N}\,dA
$$
times probability on the row frame. One verification takes the Laplace transform at each positive Hermitian $D$. The original Gaussian gives $\pi^{Nf}\det(D)^{-f}$. Congruence by $D^{-1/2}$ on $A$ has Jacobian $\det(D)^{-N}$, by diagonalization. At identity the matrix integral is $\Gamma_N(f)$ by the Cholesky factorization $A=LL^\dagger$ with positive diagonal. Its Jacobian is $\prod_i 2 L_{ii}^{2(N-i)+1}$ by triangular differentiation, and all off-diagonal Gaussian integrals give $\pi$. Uniqueness of the Laplace transform after a fixed exponential tilt proves the formula. Right-unitary invariance fixes the conditional frame measure.

With $\operatorname{tr} H_a H_b=\delta_{ab}/2$ on the defining representation, change $A-B$ to $c=\operatorname{tr}(A-B)/N$ and $\mu_a=\operatorname{tr}(H_a(A-B))$. The trace-orthonormal coordinates are $\sqrt N c,\sqrt2\mu_a$. The Euclidean trace volume is $2^{N(N-1)/2}$ times the entry volume, giving $d(A-B)=J_N\,dc\,d^k\mu$. Substituting $\mu=0$ is justified by the continuity of the Gaussian-weighted Gram integral there. For example the two zero-extended Gram densities with half a Gaussian each are in $L^2$ since $a\ge0$. Translation and Cauchy–Schwarz give continuity and exponential decay in the difference from the remaining half, since $\|A-B\|_{\rm HS}\le\operatorname{tr}A+\operatorname{tr}B$ on positive matrices. Polynomial or bounded continuous scalar tests after the frame average follow by truncation and dominated convergence, since the positive-cone boundaries have zero entry volume for fixed difference. Integrate the difference trace with either sign. This proves (5). The minor identities are Cauchy–Binet and the meson singular values follow from the two commuting Gram matrices.

## 3. A finite factorial formula and checks

For $0\le i,j<N$ put
$$
 D_{ij}(c)=\sum_{h=0}^a \binom ah c^{a-h}
               \frac{(a+h+i+j)!}{(2V)^{a+h+i+j+1}},\qquad
 P_a(c)=\frac{\pi^{N(N-1)/2}}{\prod_{j=0}^{N-1}j!}\det[D_{ij}(c)] .            \tag{6}
$$
To prove the second identity diagonalize $B$. Infinitesimal conjugation on each off-diagonal pair gives the squared difference of the eigenvalues. Expand both Vandermonde determinants and integrate term by term to obtain a constant times the Hankel determinant in (6). At $a=0$ and $2V=1$, comparison with $\Gamma_N(N)$ fixes the constant, since $\det[(i+j)!]=\prod_{j=0}^{N-1}(j!)^2$ by the triangular decomposition of $\binom{i+j}i$ using $\sum_r\binom ir\binom jr$. Thus no group-volume convention is hidden in (6). Apply $c^j\mapsto j!/(VN)^{j+1}$ to finish (5). The resulting coefficient is positive. All terms scale as $V^{-m}$.

For reference the group volumes in the chosen metric are
$$
 \operatorname{vol} U(N)=
     2^{N^2/2}\frac{(2\pi)^{N(N+1)/2}}{\prod_{j=0}^{N-1}j!},\qquad
 \operatorname{vol} SU(N)=\operatorname{vol} U(N)\frac{\sqrt N}{2\pi\sqrt2}.
$$
For the first formula start with the Hilbert–Schmidt metric. The first-column map $U(N)\to S^{2N-1}$ has vertical group $U(N-1)$. Horizontal imaginary phase has its round length and the $2N-2$ mixing directions have $\sqrt2$ times their round length. Multiply the round sphere volume by $2^{N-1}$ at each step and scale the final metric by two. For $SU(N)$ the central circle has length $2\pi\sqrt{2N}$ and the product cover has degree $N$. This includes $\operatorname{vol}SU(1)=1$.

The same formulas offer a check for **$U(N)$** with the same metric and all generators present. For $f\le N$ use (2) with $U$ instead of $SU$ and $U(0)$ trivial. For $f\ge N$ impose the extra unit trace moment $\mu_0=\sqrt{N/2}\,c$. Hence
$$
 I^{U}_{N,f}(V)=2^{N^2+N/2}
     \left(\frac{\pi^{Nf}}{\Gamma_N(f)}\right)^2
             \frac{\Gamma_N(2f-N)}{(2V)^{N(2f-N)}} .                         \tag{7}
$$
At $f=N$ the two derivations agree exactly. For $N=1$, (7) also follows by integrating the common radius of two independent complex $f$-vectors. [The exact checks](check_mesons.py) compare these normalizations and moments and integrate (6). These checks concern the finite-dimensional scalar coefficient. They do not estimate a cutoff-dependent gauge integral.

## 4. A direct finite-mixture sampler

[mesons.py](mesons.py) draws the two rescaled matrices, including their relative orientation, for (3), (5) or (7). For example run

```sh
python3 -I -B -W error mesons.py 3 4 --volume 16 --samples 3000
```

This samples the limiting scalar law. It performs no gauge Markov chain, has no finite-mass extrapolation parameter and should not be used as data for the original signed vacuum away from the limit.

Here is the derivation for $SU(N)$ with $f\ge N$. For each partition $a\ge\lambda_1\ge\cdots\ge\lambda_N\ge0$ put $q=|\lambda|$, $p=Na-q$, and
$$
 d_\lambda=\prod_{i<j}\frac{\lambda_i-\lambda_j+j-i}{j-i},\quad
 e_\lambda=\det\left[\binom a{\lambda_i+j-i}\right]_{i,j=1}^N ,
$$
with out-of-range binomials zero. Use the following **positive integer weights**:
$$
 w_\lambda=e_\lambda d_\lambda\,p!\,2^p N^q
                    \prod_{i=1}^N(f-i+\lambda_i)! .                           \tag{8}
$$
There are $\binom fN$ choices. Conditional on the partition:

1. Draw $c>0$ Gamma of shape $p+1$ and rate $NV$.
2. In a lower triangular $L$ take independent real positive diagonals with $L_{ii}^2$ Gamma of shape $f-i+1+\lambda_i$ and rate $2V$, and independent complex lower entries of density $(2V/\pi)e^{-2V|z|^2}$. Draw an independent Haar unitary $U$. The smaller Gram is $B=ULL^\dagger U^\dagger$.
3. Take the larger Gram $B+cI$, a fair sign assigning the two Grams, and the independent row frames of section 2. Equivalently use any square factor $DD^\dagger$ of each Gram on the left of its row frame.

For $U(N)$ use just $\lambda_i=a$ for all $i$ and $c=0$. For $f<N$ use (3) with two independent singular frames and a shared uniform orthonormal $f$-frame in $\mathbb C^N$. A special unitary rotation is as transitive on such frames as a unitary rotation because $f<N$. The code uses standard complex Gaussian QR with diagonal phase correction. The categorical weights are computed as integers. Continuous sampling and matrix factorizations use floating point.

**Derivation of the mixture.** For $x$ the eigenvalues of the smaller Gram define the Schur polynomial
$$
 s_\lambda(x)=\frac{\det[x_i^{\lambda_j+N-j}]}{\det[x_i^{N-j}]} .
$$
Multiply the denominator by $\prod_i(x_i+c)^a$ and expand the determinant by Cauchy–Binet in the monomial basis. This gives
$$
                  \det(B+cI)^a=\sum_\lambda e_\lambda c^p s_\lambda(x).         \tag{9}
$$
The binomial minor counts nonintersecting paths with unit time steps and height increments zero or one, from ordered heights $N-j$ to $\lambda_i+N-i$ in $a$ steps. In the determinant expansion swapping tails at the first intersection cancels all intersecting families. The other families preserve order, and rising as early as possible gives at least one such family. The same proof applies to each leading minor. Thus fraction-free elimination with positive pivots is valid.

Write $\Delta_\lambda(B)=\prod_{i=1}^N\det(B_{[i]})^{\lambda_i-\lambda_{i+1}}$ for the leading principal minors, with $\lambda_{N+1}=0$. Then
$$
             \int_{U(N)}\Delta_\lambda(UBU^\dagger)\,dU
                          =s_\lambda(x)/d_\lambda .                           \tag{10}
$$
For completeness, in the tensor product of $\lambda_i-\lambda_{i+1}$ copies of $\bigwedge^i\mathbb C^N$ over all $i$, take the unit tensor of the initial coordinate wedges. Its diagonal matrix element is $\Delta_\lambda$ by the minor formula. Its weight $\lambda$ is lexicographically maximal, of multiplicity one. Indeed to attain each successive maximum every eligible wedge must contain that coordinate. The cyclic unitary span is irreducible, since each orthogonal irreducible projection preserves that one-dimensional weight space. Its character on diagonal matrices is $s_\lambda$. To see this last step directly, multiply the character by the alternating denominator. The product is alternating with top monomial $x^{\lambda+(N-1,\ldots,0)}$ of coefficient one. By Schur orthogonality the character has Haar norm one. Diagonalizing a unitary gives the squared modulus of the denominator as eigenangle Jacobian, by differentiation in each off-diagonal pair. The normalizing constant for probability angles is $1/N!$ by integrating the squared alternant. Thus the squared coefficients of the alternating product sum to $N!$ by Fourier orthogonality. The orbit of the top monomial already accounts for all of it. Polynomial continuation gives the formula also at positive eigenvalues. Coalescing the eigenvalues at one in the determinant quotient gives $d_\lambda$ by Vandermonde expansion in the exponents. Averaging the rank-one projector now proves (10).

Use (9)–(10) in (5) and absorb the unitary conjugation into the choice of the smaller Gram. Cholesky gives $\Delta_\lambda(LL^\dagger)=\prod_i L_{ii}^{2\lambda_i}$. This is exactly the independent triangular law in step 2, with the stated symmetrization. Up to the common $\pi^{N(N-1)/2}$ the integrated weight is
$$
     e_\lambda d_\lambda
       \frac{p!}{(NV)^{p+1}}
       \frac{\prod_{i=1}^N(f-i+\lambda_i)!}{(2V)^{Nf+q}} .
$$
Clearing common denominators yields (8). Conditional on every partition the two independent contributions $VNc$ and $2V\operatorname{tr}B$ have Gamma shapes $p+1$ and $Nf+q$, both at rate one. The sum has shape $2Nf-N^2+1$, a separate check on the radial law. The number of partitions grows with both ranks. The sampler is most useful for small and intermediate ranks.
