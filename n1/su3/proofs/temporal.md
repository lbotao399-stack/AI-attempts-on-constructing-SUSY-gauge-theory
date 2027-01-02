# Reflected words, contacts and volume-independent spatial embeddings

OpenAI Codex, 2027-01-01. B04–B06. We transfer the
[temporal forms §§1–5](../../research/overlap_adjoint_20261205/sources20_temporal_forms.md)
to the [octet law](finite.md). We work at fixed positive $a$, fixed
even time period and arbitrary even spatial extents, $B=0$. The algebra
includes zero mass. Uniform estimates use $m\ge\mu$, $0<\mu\le1$.
The negative part of the reflection form is bounded here, with no claim
of decay in the cutoff required for B02 and the remaining part of B03.

## 1. The source space

Take sums of words $P=\sum_\alpha L_\alpha(U)\prod_j(f_{\alpha j}(U)\lambda)$
in the given order. Use bounded continuous coefficients on the admitted
support and project to site-gauge singlets on the whole polynomial.
The same bounds apply to bounded measurable coefficients. Define
\[
 \|P\|_\mu=\inf\sum_\alpha\|L_\alpha\|_\infty
       \prod_j\mu^{-1/2}\sup_U\|f_{\alpha j}(U)\|_2 .
\]
Take the infimum over such decompositions before imposing singlet
conditions on individual rows. The exterior coefficient norm of a
simple wedge is the square root of its Gram determinant, hence bounded
by the product of the row norms. This proves definiteness.
Joining and concatenating sums give the triangle and product inequalities
with constant one.

Let $\omega_m$ be the normalized functional of finite §5. At positive
mass Gaussian integration gives ordered even words as Pfaffians with
entries $-f_i M_m^{-1} f_j^T$ times the physical vacuum coefficient,
as follows by the source square in finite §4. Factor the matrix of $2k$
rows as $F=LQ$ with $QQ^*=1$ on their span, treating dependent rows
as zero wedges. Then $|\det L|\le\prod\|f_i\|_2$ and the compressed
skew matrix has norm at most $1/\mu$. Its Pfaffian has modulus at most
$\mu^{-k}$ by squaring. Odd words vanish. Integrating with the positive
gauge times vacuum weight proves $|\omega_m(P)|\le\|P\|_\mu$ without
a volume price for every word and product. Fixed local bounded
coefficients give uniform bounds by expansion in the finitely many
coordinate rows, including all 32 entries per site. Growing support
must pay its actual row norms. The physical field of finite §2 costs
$1/(\sqrt2 a^{3/2})$ per point and a sampled smooth test costs
$\sqrt{a/2}(a^4\sum|f(ax)|^2)^{1/2}$ before the factor $\mu^{-1/2}$.

At zero mass use the undivided minors of finite §4. For example the
unweighted coefficient vector of the Gaussian has norm at most $2^{16V}$
by the compression bound on every Pfaffian. Pairing complementary
coordinates and using [the lower bound](mass.md) gives the finite
estimate $|\omega_0(P)|\le 2^{16V}U_\beta\|P\|_\mu/L$.
The massive estimate was never applied to a singular propagator.

## 2. Reflection and time smearing

Lift spinors antiperiodically to the integer cover on every axis and
links periodically. Translations $\tau_s$ of the time labels translate
links as well. They act by signed row permutations and thus isometries,
with $\tau_{N_4}=(-1)^{\deg}$ on parity words. Translation preserves
the integral by the same change of variables, of determinant one since
each site has 32 coordinates. Reflect at $t=1/2$ by the signed site
permutation $r$ for $t\mapsto1-t$. The reflected links $U^\theta$
are $U_j(\mathbf x,1-t)$ for spatial directions and
$U_4(\mathbf x,-t)^{-1}$ for time. Define the antilinear order reversal
$\Theta L=\overline{L(U^\theta)}$, $\Theta\lambda=S\lambda$ with
$S=C\gamma_4 r$. The real symmetric involution $C\gamma_4$ has two
eigenvalues of each sign. Thus $\Theta^2=1$ and
$\Theta\tau_s=\tau_{-s}\Theta$. The map preserves the singlet algebra,
the norm, and every spin seam.

Time reflection reverses the time difference while the spatial
differences are carried by $r$. Hence
$X(U^\theta)=\gamma_4 r X(U)^*r\gamma_4$. For $Y=\Gamma\gamma_4r$
this gives $H(U^\theta)=Y H(U)Y$ with $Y^*=-Y$.
Odd spectral calculus gives the same rule for the sign, whence
$D_m(U^\theta)=\gamma_4rD_m(U)^*r\gamma_4$.
Since $\bar D_m C=C D_m^*$ and $C$ anticommutes with $\gamma_4$,
$M_m(U^\theta)=-S^T\bar M_m(U)S$. The minus is the reversal of the
two generators. The determinant of $S$ is one, as is reversal of all
$32V$ generators. The gauge part is unchanged because the real trace
and the bump convolution are invariant under inversion. Therefore
$\omega_m(\Theta P)=\overline{\omega_m(P)}$, including at zero mass.

For $\sum_{\mathbf t}h(\mathbf t)\prod_j\tau_{t_j}P_j$ the norm is
bounded by $\|h\|_{\ell^1}\prod_j\|P_j\|_\mu$ with the same difference
bound for two tests. This gives a continuous time-word representation.
The reflected pairing $R(P,Q)=\omega_m((\Theta P)Q)$ is Hermitian,
and $|R(P,Q)|\le\|P\|_\mu\|Q\|_\mu$ on the massive interval.
For the positive-time algebra define
$\delta=\sup_{\|P\|_\mu\le1}[-R(P,P)]_+$. We have $0\le\delta\le1$,
so the negative part costs at most $\delta\|P\|_\mu^2$.
The zero-mass bound in §1 can replace 1 for that box. These bounds
give no asymptotic positivity.

## 3. A faithful map of whole ordered words

Let $K=-C^{-1}$, ultralocal in site and colour. With left derivatives put
$T=\exp(\sum_{i<j}K_{ij}\partial_j\partial_i)$.
Represent a raw word $P$ by $TP$, using the transported norm
$\|A\|_{\rm chart}=\|T^{-1}A\|_\mu$, functional $\omega_mT^{-1}$,
adjoint $T\Theta T^{-1}$ and composition
$A\star B=T((T^{-1}A)(T^{-1}B))$. These identities prove associativity,
the adjoint reversal rule and equality of every reflected pairing.
In fact $SKS^T=-\bar K$, so the order reversal compensates the
contraction sign and $\Theta$ commutes with $T$. Inversion changes
the sign of the exponent. Thus approximation error in this map is zero.

On one ordered list the exponential sums over disjoint partial
pairings. Each pair $i<j$ contributes $f_iKf_j^T$, with the permutation
sign bringing all selected pairs first and preserving the order of
the unpaired slots. The factorial cancels the permutations of even
pair operators. This proves the rule in every parity, including equal
times and all repeated positions. In particular two linear chart words
multiply to their exterior product plus their contact. A permutation
of odd rows carries its exterior sign. The chart is invertible prior
to integration, so saturation is unchanged. It is an insertion
coordinate convention, distinct from postulating an interacting
canonical anticommutator.

## 4. Common approximants

Embed any fixed cylinder word by the same lifted paths, values and
coordinates in all larger boxes, choosing spatial representatives with
seams outside its support. Changing the location of a seam is a signed
site-frame change on the spin line with determinant one. The time
circle is fixed. Local parallel transports and finite differences
therefore agree exactly after restriction. Include also finite products
and sums of such words with rows dressed by $D,D^*$, fixed finite powers
and their fixed local link derivatives. Polynomial truncation at $k$
in finite §2 has radius $2k+1$ and uniform row error at most
$49q^{k+1}$ times the initial row norm for a single $D$.
For marked derivatives use the polynomial times geometric tail proved
there. Telescoping products bounds their error by the sum of the
individual errors times the remaining uniform norm bounds. Every
truncated row uses actual links and agrees across boxes once the
enlarged spatial radius fits. The same construction applies to norm
limits with prescribed summable spatial tails. Arbitrary nonlocal
coefficients are not claimed to have local approximants.

For reflected products the normalized error is bounded by
$\|P-P_k\|_\mu\|Q\|_\mu+\|P_k\|_\mu\|Q-Q_k\|_\mu$ on the massive
interval. The same bound holds for changes to the negative part of
a diagonal pairing by the Lipschitz property of $[\,\cdot\,]_+$.
Transporting through §3 and the isometric time operations retains
these bounds. All contact contractions of finite rows have the same
spatial support union, since $K$ is onsite. Thus adjoints, products,
time smearings and contacts use one common sequence of approximants.
