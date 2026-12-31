# Actual finite-defect exponential overlap zeros: nonzero Wilson branch and common neighboring tail block

This extends accepted B7 finite-defect zero multipole dichotomy and U13 literal pure-gauge exterior halfspace UCP. It identifies the alternative exponential-tail branch quantitatively in an axial direction and proves a weaker actual local tail overlap for two opposite-chiral exponential zeros of a fixed finite defect. It does NOT exclude exponential zeros or supply a nonzero gauge jet on their critical exponential profiles. No generic finite-action exterior or ensemble probability claim.

## 1. Exact longitudinal complex representation and removal of physical poles

Let actual gauge be identity outside a finite link set, φ actual nonzero ell2 overlap zero on the EXPONENTIAL branch of B7-U13-actual-finite-defect-zero-multipole-dichotomy-and-balanced-gauge-jet-lifting-dec31.md (actual Fourier analytic strip). Use p=(p_1,k), z=exp(i p_1), transverse real k∈T³. W_⊥=Σ_{j>1}(1−cos k_j)=Σ w_j, S_⊥²=Σ sin² k_j, and
ω²=a(k)+2W_⊥−W_⊥(z+z^-1), a(k)=1+2Σ_{i<j transverse} w_i w_j,
w=W−1=W_⊥−(z+z^-1)/2, Q=iΣγ sin p.
For W_⊥>0 the free Wilson square root ω, chosen positive on real torus, has inside unit disk its branch cut precisely [0,z0(k)] on positive real axis, where z0+z0^-1=2+a/W_⊥, 0<z0<1. Exact free inverse G0=I−Q/(ω+w), and G0 X0=ω(2I−G0).

Write b=(X−X0)H^-1/2 φ compact supported, and c_t=(H0−H)(H+t)^−1 φ compact supported on one fixed finite stencil. Exact endpoint resolvent identity (H^-1/2−H0^-1/2)φ gives
C(p)= (1/π)∫_0∞ t^-1/2 ĉ_t(p)/(ω(p)^2+t) dt,
φ̂(p)=−(1/2) G0(p) [b̂(p)+X0(p) C(p)].
Here b̂ and all ĉ_t Laurent polynomials in z and transverse exp(ik), of common finite support degree L0, with coefficient norm O((γ+t)^-1) for ĉ_t and O((γ+t)^-2) for its t derivative; t complex analytic off negative actual H spectrum. The formula is exact on real torus, then holomorphic continuation in z off cut and free poles.

The only potential massless pole inside disk off cut occurs at positive z=r(k)=sqrt(1+S_⊥²)−sqrt(S_⊥²) if w(r,k)<0; negative root −r has w>0, no pole. (Generic k, S_⊥>0.) Exponential φ means φ̂ initially analytic near real torus, hence residue at r(k) vanishes for k near0. The physical pole region w(r,k)<0 is connected away k0: in variables w_i∈[0,2], condition W_⊥²−S_⊥²<1 is radial star-shaped since along tw it is convex quadratic t²C−2tW with endpoint values <1; each choice of transverse signs connects to small k, and small punctured three-ball connected. No other all-sin-zero corner is in region. Residue is real-analytic there (r analytic away S_⊥=0 and ω²=w²>0, no cut). Thus identity theorem kills all physical pole residues. Outside this region G0 has no physical pole. The exceptional boundary where pole meets branch will be avoided by local saddle neighborhoods, or by contours strictly outside all branch roots.

## 2. Nontrivial Puiseux branch at each maximum-saddle neighborhood

Fix an open transverse neighborhood where W_⊥>0, w(z0,k)≠0, e.g. each maximum saddle identified below. Near ω²=0, exact resolvent subtraction gives
C(p)=ω^-1 c(p)−d(p),
c= Fourier[(H0−H)(H−ω²)^−1 φ],
d= Fourier[(H0−H) H^-1/2 (H−ω²)^−1 φ].
Indeed (H+t)^−1=(H−ω²)^−1−(t+ω²)(H+t)^−1(H−ω²)^−1 and the scalar Stieltjes integral of1 is1/ω. c,d analytic in ω² and Laurent polynomial stencil with analytic coefficients. Since G0 X0=ω(2−G0), the 1/ω cancels in φ̂ and φ̂ is holomorphic in local square-root parameter ω (no negative powers). Equivalently, writing S²=Σ sin² p, its odd Puiseux part is
(ω/2)[d−Q(−b̂+c+w d)/S²],
where c,d are even functions of ω. Here S²=−w² at branch and nonzero by hypothesis. The exact expression follows from G0=I−Q(ω−w)/S². Its odd coefficient may vanish to high order.

We prove it cannot vanish to ALL orders identically on any such real-open transverse k neighborhood. If it did, φ̂ would be holomorphic through initial branch point z0 for each k in that neighborhood. The two Stieltjes boundary branches on the interior cut z∈(0,z0) continue analytically locally: parameter ω²=−t, t>0, contour deformation around the local simple Stieltjes pole is allowed because t^-1/2 c_t is analytic near every positive t (actual H gap), and remaining parts holomorphic. Thus jump as function of t>0 is real-analytic along whole cut, with no free denominator zero there (ω=±i√t, real w). Zero initial jump implies zero everywhere by analytic continuation; the branches glue through cut. With physical massless poles already removed, φ̂ then holomorphic on punctured disk for these k.

There is at most a finite-order pole at z=0. Indeed let s=ω², |s|≍|z|^-1 there. Uniformly in directions up to the two boundary values on the negative real cut, C(s,z)=O(|z|^-L0 / |s|). To check near negative axis write s=−T+iε, T large; on t∈[T/2,2T] subtract f_z(T), f_z(t)=t^-1/2 ĉ_t(z). Derivative bound ≤C |z|^-L0 T^-5/2 and |t−T|/|t−T+iε|≤1 give remainder O(|z|^-L0 T^-3/2). Constant term uses bounded complex logarithm difference of interval endpoints, times f_z(T)=O(|z|^-L0 T^-3/2). Far t<T/2 denominator≥T/2 and f integrable; t>2T denominator≥t/2. Away negative-axis sector the same bound immediate. On approaching cut take limiting values. G0=O(1) at z0 actual origin because w∼−1/(2z) dominates ω=O(z^-1/2), Q=O(z^-1); X0=O(z^-1). Thus φ̂=O(|z|^-L0) uniformly, including through the glued cut. Cauchy's removable pole theorem gives finite principal part at z=0. All longitudinal Fourier coefficients φ_n(k) vanish for positive n>L0 for each k in the open neighborhood (convention φ_n=(2πi)^−1∮ z^{n−1}φ̂ dz).

But exponential spatial decay gives φ_n(k) analytic in transverse k, so vanishing on open k implies all real k for each n>L0. Then φ supported on longitudinal halfspace, impossible by accepted actual fractional halfspace UCP. Contradiction. Therefore on EVERY such open neighborhood at least one odd Puiseux coefficient as analytic function of k is not identically zero. In particular at each maximum saddle there is some finite transverse Taylor order of some odd coefficient nonzero; all coefficients cannot be identically zero near saddle. No inference that value at exact saddle nonzero.

## 3. Actual axial branch asymptotics by beta integral and Laplace method

The maximum z0(k)=1/2 is attained exactly at the three transverse single-doubler points k_s=(π,0,0) or permutations (π and −π same torus point). Indeed a/W_⊥≥1/2, with equality only W_⊥=2 and one w_j nonzero: for W≤2 use a≥1; for W>2 minimal pair sum at concentrating bounded w_i≤2 gives strictly larger ratio. At each saddle w(z0)=3/4 nonzero. Expand k=k_s+ξ:
a/W_⊥=1/2+ξ_s²/8+7Σ_{j≠s}ξ_j²/8+O(|ξ|⁴),
log z0(k)=−log2−ξ_s²/12−7Σ_{j≠s}ξ_j²/12+O(|ξ|⁴).
Thus maxima isolated nondegenerate.

On a fixed small neighborhood of each saddle shrink the longitudinal contour to branch cut for n>L0 (no physical poles; small circle at zero vanishes by polynomial bound above with no gluing required). Choose orientation of jump J so
φ_n(k)=(1/2πi)∫_0^{z0(k)} z^{n−1} J(z,k) dz.
Near endpoint write J(z,k)=Σ_{l≥0} C_l(k) (1−z/z0(k))^{l+1/2}, uniform convergent expansion, analytic vector coefficients, some nonidentically zero near EACH saddle by §2. Away fixed relative endpoint contribution exponentially smaller than z0(k)^n, by uniform positive margin and polynomial origin bound. Beta integrals ∫_0^1 t^{n−1}(1−t)^{l+1/2}dt=Γ(n)Γ(l+3/2)/Γ(n+l+3/2) give for any fixed L a uniform asymptotic
φ_n(k)=z0(k)^n n^{-3/2} [Σ_{l=0}^L n^{-l} A_l(k)+O(n^{-L-1})],
with real-analytic vector A_l, triangular linear combination of C_0,...,C_l, nonzero diagonal coefficient Γ(l+3/2)/(2πi). Remainder uniform by bounded Taylor tail and beta estimate; hence at least one A_l has nonzero finite Taylor coefficient at saddle. Outside the union of saddle neighborhoods all branch roots ≤1/2−c. A contour radius 1/2−c/2 (reduce c to remain positive) lies beyond cuts and unchanged physical poles are removable; formula uniformly bounded on this compact k/contour set, so exterior contribution O((1/2−c/2)^n). Potential branch/pole coincidence at other k lies below contour and causes no problem.

For each saddle let h_l be first nonzero transverse Taylor degree of A_l there (∞ if identically zero locally) and α_s=min_l(l+h_l/2)<∞. For transverse raw coordinate x_⊥ with x_⊥/sqrt(n)→y in a fixed compact set, inverse Fourier in k and Laplace rescale ξ=η/sqrt(n). The contribution of this saddle is
2^-n n^{-3−α_s} (-1)^{x_s} [F_s(y)+o(1)],
where F_s is Fourier transform of nonzero vector polynomial times the positive anisotropic Gaussian exp(−η_s²/12−7Σother η_j²/12). Proof: use enough terms L>α_s; dominated Gaussian from nondegenerate maximum and uniform beta remainder, Taylor expand A_l; only l+h_l/2=α_s terms survive. Their leading polynomials have distinct homogeneous degrees h_l for distinct l, so cannot cancel identically. Gaussian-polynomial Fourier transform nonzero analytic vector. Corrections in log z0 and beta expansion are higher after taking minimal exponent. Error o(1) uniform compact y. This is genuine fixed finite-defect exponential-branch asymptotic in an axial/parabolic transverse scaling; constants depend on the fixed field and zero vector.

Taking α=min of three α_s and summing leading saddles,
φ(n,x_⊥)=2^-n n^{-3−α}[Σ_{s:α_s=α}(-1)^{x_s}F_s(y)+o(1)].
The three parity characters on {0,1}³ independent, so for at least one parity class ε its vector function F_ε(y) is nonidentically zero. Its nonvanishing set open dense. In particular every exponential finite-defect zero has nonzero axial tail with exact rate 1/2 and polynomial prefactor along some such parabolic ray/parity, even if the singularity at real massless p0 is removable. This does not contradict exponential decay; instead identifies its Wilson-branch contribution. No uniform lower constant over varying defect fields.

## 4. Genuine weaker local overlap, not yet a two-pulse jet for critical exponential profiles

For two opposite-chiral exponential zeros of the SAME finite defect, choose for each a parity class with nonzero analytic leading function, then y in the common open dense nonvanishing sets. At same axial n and transverse x≈sqrt(n)y choose two bounded integer offsets in a fixed 2³ parity neighborhood realizing their respective parities. Each zero has nonzero normalized local amplitude at its chosen site, with its own tail amplitude 2^-n n^{-3−α}. Thus the two actual tails cannot be spatially separated by diverging raw distance in every far axial block: there is a shared sequence of fixed neighboring blocks with both amplitudes nontrivial relative to their own leading tail scales. They need NOT be nonzero at the same site (distinct parity support possible).

More explicitly on any fixed raw offsets h, after normalization each profile converges to
2^{-h_1} Σ_{s:α_s=α} (-1)^{ε_s+h_s} F_s(y),
a nonzero finite sum of directional exponential/doubler parity profiles. Unlike the algebraic multipole branch, these are NOT constant or tempered profiles; they are critical at free Wilson square-root branch rate. One cannot assert convergence in the slower exponential weights needed for actual polar derivative source: inward offsets amplify 2^{|h_1|}, and the original far compact core may contribute at comparable exponential order. Thus fixed-pattern kernel locality alone does not transfer the earlier free constant two-pulse scattering. A genuine response theorem for these branch profiles (or direct analytic branch-amplitude gauge variation) remains necessary. Mixed algebraic/exponential case also not completed here (if algebraic leading angular vector nonzero on chosen axis, weaker overlap follows immediately; otherwise higher angular/multipole orders needed).

This is a deterministic actual finite-defect asymptotic and weaker local overlap result, not exponential-zero exclusion, not generic finite-action ℓ4 case, not physical probability or old sharp-height variance closure.