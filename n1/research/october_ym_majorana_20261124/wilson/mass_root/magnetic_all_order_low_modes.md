# Magnetic near-zero pairs at every fixed power of the running coupling

Use the same two equal constant-flux planes, thermal spin structure, and genuine compact links as the [magnetic rank example](magnetic_low_rank_sharpness.md). For each integer $K\ge1$ there is a real polynomial $\delta_K(B)=\sum_{j=1}^K d_{2j}B^j$ and a constant $C_K$ independent of $N$ and the flux degree such that the original Wilson operator at mass $-\delta$ has at least $d^2=(BN^2/(2\pi))^2$ singular pairs of amplitude at most

$$
                   C_K B^{K+1/2}+|\delta-\delta_K(B)|.                        \tag{1}
$$
For the repeated physical pin subtract at most $6V_j$ pairs from this lower bound. At $\delta=bK_0/\log N$ with $b,K_0>0$ fixed, for each fixed $K$ choose a quantized flux as below. Then at least $cN^4/(\log N)^2$ pairs lie below $C_{b,K_0,K}(\log N)^{-K-1/2}+C/N^2$. The uniform counting law on arbitrary histories therefore remains sharp in rank even at thresholds smaller than any specified fixed inverse power of $\log N$, by choosing the correction order for that power. This statement is pointwise on the selected backgrounds and their open neighborhoods at strictly increased tolerance; it does not assign them a weight in the original signed measure.

## Finite oscillator recursion

Put $s=\sqrt B$, $D_i=\nabla_i/s$ on the positive charge. In each plane $(x,y)$ define $a=(D_x-iD_y)/\sqrt2$ and $c=(\gamma_x-i\gamma_y)/2$, the boson and spin annihilation operators. Write $\gamma_*=\gamma_0\gamma_1\gamma_2\gamma_3$. The ground space consists of the $d^2$ magnetic ground labels times the single spin ground state. In every such copy the continuum leading operator and its Hermitian square are

$$
 A_1=\sum_i\gamma_iD_i=\sqrt2\sum_{\rm two\ planes}(c^\dagger a-c a^\dagger),\quad
 K_1=\gamma_*A_1,\qquad K_1^2=2\sum_{\rm two\ planes}(a^\dagger a+c^\dagger c).
$$
The last equality follows from the canonical boson commutator and spin anticommutator; the cross-plane terms cancel. Thus on a positive total oscillator-spin level $l$, $K_1^{-1}=K_1/(2l)$. All operators used below act identically on the $d^2$ ground labels. Indeed applying any creation words to arbitrary ground states gives their ordinary oscillator inner products times the inner product of the original ground labels, by commutation. No completeness assertion is needed outside the subspaces generated from these states. The same construction on negative charge is obtained by complex conjugation combined with the constant charge-conjugate equivalence of the Euclidean gamma representation; equivalently take the opposing spin and boson polarizations in both planes.

On smooth continuum sections the original lattice shifts are samples of the unitary displacement $e^{sD_i}$. After expanding the forward and backward terms, the degree-$l$ Wilson coefficient for $l\ge1$ before the mass is

$$
 A_l=\frac1{l!}\sum_i\gamma_iD_i^l\quad(l\text{ odd}),\qquad
 A_l=-\frac1{l!}\sum_i D_i^l\quad(l\text{ even}).
$$
Each $\gamma_*A_l$ is Hermitian. Take a unit oscillator-spin ground vector $u_0$; its chirality is a sign $\epsilon$. Seek coefficients $u_j\perp u_0$ for $j>0$ and $d_l$ so that the formal residual of $\sum_l s^l(A_l-d_lI)$ on $\sum_j s^ju_j$ vanishes through a prescribed degree. At $l=1$ take $d_1=0$. At order $r\ge2$ form the known uncorrected term

$$
 R_r=\sum_{l=2}^r A_l u_{r-l}-\sum_{l=2}^{r-1}d_lu_{r-l}.
$$
Set $d_r=\langle u_0,R_r\rangle$ and

$$
              u_{r-1}=-K_1^{-1}\gamma_*(R_r-d_r u_0).
$$
The vector to invert is orthogonal to the ground; only finitely many positive levels occur. The coefficient $d_r$ is real: the residual through degree $r-1$ vanishes, so $\epsilon d_r$ is precisely the degree-$r$ coefficient of the real Hermitian form constructed from the preceding real mass coefficients, the polynomial trial vector, and $\gamma_*\sum_l s^l A_l$. This argument also verifies the induction for every finite order. Boson parity sends $D_i$ to $-D_i$, fixes the ground, and relates $s$ to $-s$. Uniqueness of the normalized recursion gives $d_r=0$ for odd $r$. In particular $A_2u_0=u_0$, hence $d_2=1$ and $u_1=0$. In $d_4$ the projection of $(A_2-1)u_2$ vanishes. Each single-axis ground fourth derivative thus contributes $-3/(24\cdot4)$, yielding $d_4=-1/8$.

The [exact rational oscillator replay](verify_magnetic_correctors.py) uses the unnormalized polynomial realization $\sqrt2a=2\partial_x$, $\sqrt2a^\dagger=x$ in each plane, and spin exterior multiplication and contraction. It checks that **each full residual vector** vanishes after correction and gives

$$
 \delta_6(B)= B-\frac{B^2}{8}+\frac{5B^3}{96}-\frac{29B^4}{1536}
                  +\frac{721B^5}{30720}-\frac{20821B^6}{737280} .                 \tag{2}
$$

## Passing to the genuine fine operator

For each ground section $\psi$ replace the oscillator-spin ground by its corrected polynomial through level $u_{2K-1}$ with mass $-\delta_K(B)$. Its continuum norm is at least $\|\psi\|_2$ by orthogonality of the correction to the ground in each copy, and at most $C_K\|\psi\|_2$ for $s\le1$. Every fixed ordered covariant derivative of length $j$ costs at most $C_{K,j}s^j\|\psi\|_2$: the normalized $D_i$ act on a finite oscillator tower independent of $N,B,d$. Taylor's integral remainder for the actual unitary straight displacements now gives $\|R\psi\|_2\le C_K s^{2K+1}\|\psi\|_2$. After $j$ additional derivatives this is bounded by $C_{K,j}s^{2K+1+j}\|\psi\|_2$, since commuting an unscaled derivative across a shift of length at most one costs the constant curvature $s^2$ or one more derivative. All Taylor polynomials at the lower orders canceled by the vector recursion, including any mixture of the degenerate ground labels.

The [Fourier sampling estimate](physical_low_singular_review.md) on the smooth scalar squared norm now bounds the sampled trial norm below by $\|\psi\|_2/2$, and the sampled exact Wilson residual by $C_K s^{2K+1}\|\psi\|_2$ uniformly in those labels. On integer vertices the continuum shifts are exactly the original link transports. The two charged spaces give $2d^2$ complex dimensions and hence $d^2$ singular pairs by the min–max principle. The mass change to $-\delta$ adds the scalar norm $|\delta-\delta_K(B)|$, proving (1). Intersecting with the terminal coisometry kernel gives the pinned version independently of its preceding history and pin strength.

For each fixed $K$, $\delta_K(0)=0$ and $\delta_K'(0)=1$. For prescribed small $\delta>0$ choose its positive local inverse and round that $B$ to the nearest multiple of $4\pi/N^2$. The mean-value theorem gives $|\delta-\delta_K(B)|\le C_K/N^2$, while $B/\delta\to1$ on the indicated physical logarithmic sequence. This proves the stated rank at the prescribed bare mass with the compact flux quantization, rather than changing that mass to fit the background.
