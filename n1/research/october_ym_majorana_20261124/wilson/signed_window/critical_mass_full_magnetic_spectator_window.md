# The full spatially summed clover spectator at the physical thermal seam

For Li Botao, OpenAI Codex. At a site $x$ let $O^{(\mu)}(x)$ be the curvature–gluino row summing the three clover planes transverse to the coordinate axis $\mu$,
$$
 O^{(\mu)}(x)u=g^{-1}
 \sum_{i<j,\ i,j\ne\mu\;\mathrm{clover\ planes}}
     \gamma_i\gamma_j F_{ij}(x)\cdot u(x).
$$
The dot is the supplied invariant adjoint color pairing, giving four spin outputs. For $\mu=0$ this is the original complete spatial-plane sum of the [magnetic spectator](../mass_root/separated_point_split_ward_mass.md), at one site. Use the compatible refinements and masses of [the integrated valence count](critical_mass_integrated_valence_spectrum.md). For each prescribed strict-subpole real sea sequence and $N^{-1}\le\eta\le c_0/\beta$ there is a deterministic $w_N$ in its interval $[-\delta,-b_{\rm val}/\beta]$ with
$$
 \left\langle\big\|O^{(0)}(0)\,
    \mathbf1_{[0,\,\eta+C_K(1+\log N)/N]}(|D_{w_N,{\rm thermal}}|)
                    \big\|_{\rm HS}^2\right\rangle_{m,s_{\rm sea}}
             \ge c_K g^{-2}N^{-P}\eta^5/\delta .                     \tag{1}
$$
Here $P<\infty$ depends on $K$, $\beta=4\log N/K$, and the valence seam is antiperiodic in time and periodic in space. The same mass works in every real sea seam, with the original oriented normalization. Pure gauge has its own deterministic choice. One may use $\delta=A\sqrt{\log\beta/\beta}$ appearing in the cited count. The observable is squared after the clover planes have been summed.

**Six independently varied plaquette leaves.** For each of the six positive planes $i<j$ at $x$ select its outgoing $j$ bond based at $x+\hat i$. Among all twenty-four clover leaves at $x$ that bond occurs only in its own positive-positive leaf: the opposite $j$ orientation on the positive $i$ side uses the link based at $x+\hat i-\hat j$, and a different plane lies in a different coordinate plane through $x$. At large periods these six bonds are distinct. Conditioning on the remainder, their six selected oriented plaquette products are independent Haar quaternions under the interior product Haar probability. Thus each $F_{ij}(x)$ is a conditioned vector plus a fixed nonzero multiple of the imaginary vector of its own quaternion. The latter has Lebesgue density $\pi^{-2}(1-|v|^2)^{-1/2}$ on the three-dimensional unit ball. The six-fold density has bounded $L^{3/2}$ norm. Rigid adjoint rotations or orientation signs from the clover convention preserve this bound.

Form the $12\times12$ complex matrix whose three blocks are the four spin rows of $gO^{(\mu)}(x)$ for $\mu=1,2,3$. Its determinant is a homogeneous polynomial of degree twelve in the eighteen real clover coordinates. It is nonzero: take the three spatial clovers mutually orthonormal in color, and the electric clovers zero. Each retained block then sees exactly one distinct spatial plane and uses an invertible spin matrix $\gamma_i\gamma_j$, so the stacked map is invertible. Substituting the conditionally translated imaginary coordinates leaves one fixed real direction in which the univariate polynomial has degree exactly twelve with a nonzero leading coefficient independent of all translations and transverse coordinates. Indeed the coefficient is the homogeneous determinant on the witness direction, incorporating the fixed nonzero leaf factors. On each line in that direction, modulus at most $v>0$ forces the real coordinate within $C v^{1/12}$ of the real part of one of its twelve complex roots, by factoring the polynomial. Fubini on the bounded six-ball domain and Hölder with the product density imply conditional Haar probability at most $C v^{1/36}$. A fixed basis equivalence controls the matrix norm. Hence outside this event the smallest singular value of the stacked unscaled $gO^{(\mu)}(x)$ is at least $cv$.

These six bonds affect at most thirty-six plaquettes and change the action by at most $72$ before multiplying by $\beta$. The [conditional bounded-degree Pfaffian comparison](critical_mass_physical_spectator_overlap.md) gives conditional cost $C e^{72\beta}v^{1/36}$ under the normalized absolute original vacuum. Its proof applies verbatim to six bonds: each finite-degree scalar polynomial in their quaternion coordinates has its sup bounded by a fixed multiple of its Haar $L^1$ norm, independently of the outside links and $N$. Choose $v=N^{-p}$ with $p=36(12+288/K)$. A union bound over all $V$ sites leaves failure probability $O(N^{-8})$. Set $P=2p$. On the complementary event,
$$
 \sum_{x,\mu\;\mathrm{sites\ and\ four\ axes}}
                  \|O^{(\mu)}(x)u\|^2\ge c g^{-2}N^{-P}\|u\|^2
$$
for every spin-color field $u$. The fourth omitted block can only increase this squared norm.

**Symmetric spin structure.** From the integrated count choose $w_N$ at which the positive all-antiperiodic comparison has mean low count at least $cV\eta^5/\delta$ for every valence twist at radius $r=\eta+4\pi/N$. Use all-antiperiodic valence and all-antiperiodic absolute sea here. Changing the common lift to this absolute probability costs at most $CV e^{-c\beta^2}$ in the count. Removing the bad local frames costs at most $CVN^{-8}$, again negligible even at $\eta=1/N$. Summing the last inequality on an orthonormal basis for this low subspace and then dropping the success indicator on its nonnegative left side gives a lower for the sum of local squared weights. In these common seam choices all site translations and proper coordinate rotations permuting the four axes preserve the absolute sea probability, the valence spectral projection, and the rows with their natural unitary spin changes. The reflection or orientation signs of the two-form and its Clifford blade enter together. Hence the full unconditioned sum equals $4V$ times the weight for $O^{(0)}(0)$. This proves (1) for all-antiperiodic valence with radius $r$ and that positive sea.

**Recovering the specified physical valence seam.** Put $H_z=\gamma_5 D_{w_N,z}$, so $|H_z|=|D_{w_N,z}|$, and take a fixed $B\ge9$ bounding its norm. At each individual field the site-diagonal blocks of any scalar polynomial $p(H_z/B)$ of degree less than $N$ are identical for all twists $z$: every closed hopping term of that length has zero winding. Spin and color factors retain their original order. Multiplication on either side by the on-site magnetic row and its adjoint likewise gives identical diagonal tests. We construct a nonnegative polynomial filter with errors small compared with the lower bound already obtained.

Fix a sufficiently large $Q_K$ and let $k=\lceil Q_K(1+\log N)\rceil$, $n=\lfloor N/(2k)\rfloor$ and $a=4\pi/n$. On the angular circle normalize
$$
 J(t)=\left[\frac{\sin(nt/2)}{n\sin(t/2)}\right]^{2k}
$$
by its integral to a probability kernel, with removable values understood. It is a nonnegative even trigonometric polynomial of degree $k(n-1)<N$. Its unnormalized integral is at least $c/(n\sqrt k)$, by restricting to $|t|\le1/(n\sqrt k)$ and using the Taylor bound for the sine ratio there. For $a\le |t|\le\pi$ its ratio has modulus at most $\pi/(n|t|)\le1/4$. Thus its normalized mass outside $[-a,a]$ is at most $C n\sqrt k\,4^{-2k}\le N^{-P-9}$ for $Q_K$ fixed sufficiently large.

Let $I=\{t:|B\cos t|\le r\}$ on this circle. Convolve the characteristic function of its $a$-neighborhood with the normalized $J$. The result is even and lies between zero and one. It therefore equals a degree-$<N$ real polynomial $p(\cos t)$, by the cosine multiple-angle identities. With $\epsilon=N^{-P-9}$ it is at least $1-\epsilon$ on $I$ and at most $\epsilon$ at angular distance greater than $2a$ from $I$. Since $t\mapsto B\cos t$ is $B$-Lipschitz, $|B\cos t|>r+2Ba$ implies this distance bound. The spectral theorem now gives at every field, writing $O=O^{(0)}(0)$,
$$
 \|O\mathbf1_{[0,r+2Ba]}(|H_{\rm thermal}|)\|_{\rm HS}^2
 \ge (1-\epsilon)\|O\mathbf1_{[0,r]}(|H_{\rm A}|)\|_{\rm HS}^2
          -\epsilon\|O\|_{\rm HS}^2 .
$$
Indeed the respective intermediate polynomial traces $\operatorname{Tr}[O p(H/B)O^*]$ agree. The row has fixed rank and $\|O\|_{\rm HS}^2\le C g^{-2}$. The filter cost is negligible against $g^{-2}N^{-P}\eta^5/\delta$. As $r+2Ba\le\eta+C_K(1+\log N)/N$, this proves the physical valence result in the positive absolute sea. Transfer to any original signed subpole sea costs at most $Cg^{-2}e^{-c\beta^2}$ by [the common signed comparison](critical_mass_signed_half_plane.md). The resulting single local squared overlap does not supply a two-time signed Ward contraction, and the valence $w_N$ need not coincide with the sea mass.
