# Low Wilson modes at the fixed negative Ward endpoint

Issue 149, Wilson–Majorana B08.3.3, input `905495c`. Li Botao, human operator. OpenAI Codex, calculation. Work at $m=-1/2592$, $\beta=4\log N/K$, fixed $K>0$, volume $V=N^4$, periodic gauge links and the physical antiperiodic temporal spin seam. On each gauge field mark an elementary face if $\|I-\operatorname{Ad}U_p\|>1/155520$. Let $P$ project onto the twelve spin and adjoint-color coordinates at each site within lattice distance four of any marked face vertex. Write $D_m$ for the original Wilson matrix and $A=D_m^*D_m$. If $n$ counts the singular values of $D_m$ below $1/10368$, including zero and all multiplicities, then
$$
 n\le\operatorname{rank}P,\qquad
 \frac{\mathbb E_j\operatorname{rank}P}{V}
 \le C_{m,K}\left(\beta^{-16/15}+\frac{j}{\beta V}+\frac1{\beta N}\right).       \tag{1}
$$
Here $\mathbb E_j$ is the original Wilson gauge expectation weighted by the complementary Majorana tensor comass of degree $2j$ and normalized by its integral. At $j=0$ this is the absolute Pfaffian law. The operator reduction below is pointwise, including at a physical Pfaffian zero.

## Local Wilson inequality

Use the four unitary forward adjoint shifts $T_\mu$ with the original spin seams, $W_\mu=I-(T_\mu+T_\mu^*)/2$ and $S_\mu=(T_\mu-T_\mu^*)/2$. The Euclidean gamma matrices are Hermitian with unit square and anticommute in distinct directions. Then $D_{-1}=W-I+S$, where $W=\sum_{\mu\,\mathrm{axes}}W_\mu$ and $S=\sum_{\mu\,\mathrm{axes}}\gamma_\mu S_\mu$ up to the common sign of the spin term. The single-axis identity $W_\mu^2-S_\mu^2=2W_\mu$ leaves
$$
 D_{-1}^*D_{-1}
 = I+\sum_{\mu<\nu\,\mathrm{axis\ pairs}}
 (W_\mu W_\nu+W_\nu W_\mu-\gamma_\mu\gamma_\nu[S_\mu,S_\nu])
 +[W,S].
$$
For a vector vanishing on $P$, a swap $[T_\mu^{\pm1},T_\nu^{\pm1}]$ on its support costs at most $\epsilon=1/155520$ in norm, also after any one preceding shift. Indeed the difference of the two paths is a unitary transport times one adjoint face chord at a translated site. A rough face in the path would put the starting or ending support within the deleted four layers. The unitary seam is flat on these elementary loops. Therefore each of the six spin commutators costs at most $\epsilon$ on such a vector, and the twelve distinct-axis terms of $[W,S]$ cost at most $\epsilon$ each.

Write $B_\nu=I-T_\nu$, so $W_\nu=B_\nu^*B_\nu/2$. Reorder
$$
 W_\mu W_\nu=\tfrac12 B_\nu^* W_\mu B_\nu
                    +\tfrac12[W_\mu,B_\nu^*]B_\nu .
$$
The first term is nonnegative. In the second, expand $B_\nu$ into two unitary terms and the commutator into its two face swaps with coefficients $1/2$. Its norm on the retained vectors costs at most $\epsilon$ including the front factor. Taking adjoints in the quadratic form gives a loss at most $2\epsilon$ per unordered pair. Thus for $P\psi=0$,
$$
 \|D_m\psi\|\ge
 \left(\sqrt{1-30\epsilon}-(1+m)\right)\|\psi\|
 \ge\frac{\|\psi\|}{5184}.
$$
The last step uses $\sqrt{1-1/5184}\ge1-1/5184$. The expansion also appears in the [fixed-mass Wilson curvature rank bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/mass_root/wilson_curvature_singular_rank.md). This localizes the [original all-face admissibility comparison](../../b08_longitudinal_control_20261128/weak_coupling/original_conditional_energy_tails.md#7-negative-endpoint-admissibility-is-a-separate-conditional-input). Min–max gives the first inequality of (1).

## Elimination of the regular sites

Let $Q$ be the compression of $A$ to $(I-P)$, $B=(I-P)AP$, and let $a=1/5184$. For $0\le z\le a^2/4$, $Q-z\ge3a^2I/4$. The multiplicity of $z$ in $A$ equals its nullity in the following matrix on the marked coordinates:
$$
 PAP-zP-B^*(Q-z)^{-1}B.                                                     \tag{2}
$$
The eliminated component of an eigenvector $\psi$ is $-(Q-z)^{-1}BP\psi$. This gives an exponential estimate with constants independent of the field, number of defects and cutoff. Indeed $\|D_m\|\le8$, $A$ has lattice range two, and $BP\psi$ is supported within two steps of the retained defect set. The norm-convergent expansion
$$
 (Q-z)^{-1}=\frac1{64}\sum_{k\ge0\,\mathrm{Neumann\ orders}}
      \left[I-(Q-z)/64\right]^k
$$
has term norm before the prefactor at most $(1-3a^2/256)^k$. A term of order $k$ reaches at most $2k+2$ steps from the set. At distance at least $R\ge3$ the eliminated vector has norm at most
$$
 \frac{256}{3a^2}\,(1-3a^2/256)^{\lceil(R-2)/2\rceil}\,\|P\psi\| .
$$
If $P=0$ the low subspace is empty. If $P=I$ equation (2) uses no inverse on regular sites.

For an invertible field write $L=P-(I-P)Q^{-1}B$ as a map from the marked coordinates into the full space. At $z=0$, let $S(0)$ denote (2). The physical inverse splits exactly:
$$
 D_m^{-1}=\big[(I-P)Q^{-1}(I-P)+L S(0)^{-1}L^*\big]D_m^* .
$$
The first term decays exponentially in lattice distance by the same finite-range series. The second term retains every interaction between the defects. For the undivided two-row source the complete expression multiplied by the oriented Pfaffian extends through the zeros by the original complementary Pfaffian polynomial. Both endpoints of the original Ward correlator and the vacuum weight remain in this identity.

Under a real change of the valence mass in a sufficiently small fixed interval about $m$, the regular compression remains strictly positive by the triangle inequality above. There $\det A=\det Q\,\det S(0)=|\operatorname{Pf}(CD_m)|^4$, with the original unitary charge conjugation $C$. Thus on a fixed field any isolated real mass zero of $\det S(0)$ of order $4k$ flips the physical Pfaffian sign exactly when $k$ is odd. Its orientation at one reference mass is needed. This criterion concerns variation in mass on the same field.

## Weighted number of rough faces

Let $E=\sum_{p\,\mathrm{faces}}(1-q_p)$ with $q_p=\operatorname{tr}_{\mathbf2}U_p/2$, $\mu$ the pure Wilson probability at $\beta$, $F_j$ the comass in (1), and $Z_m,Z_{\rm g}$ the signed and pure partitions. We give the quantitative comparison needed at a fixed negative mass. On $E/V\le\beta^{-1/2}$ one has
$$
 \log F_j\le \log|\operatorname{Pf}(CD_m(I))|+C_m(V\beta^{-1/8}+j).        \tag{3}
$$
To see this partition each axis into intervals of lengths in $[l,2l]$, $l=\lfloor\beta^{1/8}\rfloor$, and average over all translations of this partition. Choose a coordinate-ordered axial tree in each box. A transformed interior link is the holonomy of its two tree paths and the link. Commuting this extra step through the later coordinates fills its loop with at most $8l$ elementary faces. The link chord is bounded by the sum of their adjoint chords, by unitary invariance and telescoping. For each position in the box the mean over full translations of each of these chords is at most $C\sqrt{E/V}$, since $\|I-\operatorname{Ad}U_p\|^2=4(1-q_p^2)\le8(1-q_p)$. The fraction of crossing links is at most $C/l$, with chord cost at most two. In one translated partition the mean link difference from the flat field in this frame is therefore bounded by $C(l^{-1}+l\sqrt{E/V})$. Both matrices use the same thermal seam. Each changed link gives a bounded-rank hopping difference with trace norm bounded by a fixed multiple of its chord. Hence the trace norm of the Wilson difference divided by $V$ is $O(\beta^{-1/8})$.

The free singular values at this mass are at least $|m|$ by the commuting-shift version of the preceding Wilson inequality. Clip the logarithm at $|m|/2$ from below. Its Lipschitz constant is $2/|m|$. The sum of the absolute ordered singular-value differences is bounded by the trace norm of the difference. The full Pfaffian log uses half the singular-value trace; the degree-$2j$ complementary norm omits the $j$ smallest paired factors. Clipping bounds it above even at zeros, with omission cost $j|\log(|m|/2)|$. This proves (3).

The [fixed-mass signed pressure](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md) bounds $\log(Z_m/Z_{\rm g})$ below by the free thermal Pfaffian log minus $C_m V(\beta^{-1/15}+N^{-1})$. Indeed $\|F(I,m)\|^N\le\operatorname{Tr} F(I,m)^N\le 2^{6N^3}\|F(I,m)\|^N$ for the source's flat Fock operator. For $Y_p=\beta(1-q_p)$ a marked face has $Y_p>\beta\epsilon^2/8$. With $0<s<t<1/2$ the pure all-subset estimate gives
$$
 \log\mathbb E_\mu\exp\!\left(s\sum_{p\,\mathrm{marked}}Y_p\right)
 \le 6V\log\!\left[1+(1-2t)^{-3/4}
                      e^{-(t-s)\beta\epsilon^2/8}\right].
$$
Expand a product with single-face increment $(e^{sY_p}-1){\bf1}_{\rm marked}$ and apply the [pure tilted-tail inequality](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/arbitrary_sea_rough_low_modes.md) to each subset. On $E/V>\beta^{-1/2}$ use $F_j\le8^{6V}$ and $\sum_{p\,\mathrm{marked}}Y_p\le\beta E$. Retaining $(1-s)\beta/2$ in the pure action costs at most $e^{C_s V}$ by the pure fixed-stiffness-ratio bound; the remaining exponential is at most $e^{-(1-s)V\sqrt\beta/2}$. Together with (3) and the signed lower bound, this proves, for each fixed $0<s<1/2$,
$$
 \frac{\mathbb E_\mu[F_j\exp(s\sum_{p\,\mathrm{marked}}Y_p)]}{Z_m/Z_{\rm g}}
 \le \exp[C_{s,m}(V\beta^{-1/15}+j+V/N)]
$$
for sufficiently large $N$. Since $F_j\ge8^{-j}|\operatorname{Pf}(CD_m)|$, normalizing by $\mathbb E_\mu F_j$ changes the right side by at most $8^j$. Jensen's inequality and the lower bound for each marked $Y_p$ now bound the expected number of marked faces. Each enlarged face contributes at most a fixed number of lattice sites, which proves (1). The same exponential-moment bound controls upper tails in units of the original signed partition before normalizing $F_j$. Integration against any normalized October gauge transition preserves the fine-field estimates with the outputs retained and marginalized.

## Projection of the original clover onto the low modes

Let $E_{\rm low}$ be the spectral projection of $A$ onto $[0,a^2/4]$. Take the Chebyshev polynomial $T_k$ characterized by $T_k(\cos t)=\cos(kt)$. For the scalar polynomial
$$
 f_k(x)=T_k\big((64+a^2-2x)/(64-a^2)\big),
 \qquad \eta=\operatorname{arcosh}\big((64+a^2/2)/(64-a^2)\big),
$$
its modulus on $[a^2,64]$ is at most one and its minimum on $[0,a^2/4]$ is $\cosh(k\eta)$. At distance at least $R>2k$ from the marked sites, $f_k(A)$ has the same rows as $f_k(Q)(I-P)$ by finite propagation. Compose these rows with the inverse of $f_k(A)$ on $E_{\rm low}$. Consequently
$$
 \|{\bf1}_{\mathrm{dist}\ge R} E_{\rm low}\|\le 1/\cosh(k\eta).
$$
This holds for every linear combination of low modes, with no dependence on their multiplicities. The left singular projection obeys the same bound by $\gamma_5$-Hermiticity and commutation of $\gamma_5$ with site cutoffs.

For an original spacetime Fourier clover column $\Phi_p$ with unit spin-plane coefficients and momentum $p$, the norm at each site is bounded by $C/\sqrt V$. The set of sites within distance $R$ of $P$ has size at most $C(1+R)^4\operatorname{rank}P$. Apply the adjoint of the preceding projection estimate to the remaining part of the column. With $g^2=4/\beta$, choose $k=\lceil2\log(2+\beta)/\eta\rceil$ and $R=2k+1$. For either singular projection this gives
$$
 \mathbb E_j\sup_{p,\sigma,v}\|E_{\rm low}\Phi_p\|^2/g^2
 \le C_{m,K}(1+\log\beta)^4(\beta^{-1/15}+j/V+1/N).                   \tag{4}
$$
The supremum includes the two temporal spins $\sigma$ and unit electric–magnetic columns $v$. The same bound holds for a column uniform on a prescribed time sheet with normalization $N^{-3/2}$: translation invariance makes the expected covered fraction on that sheet equal to the expected spacetime fraction. This assertion is at a prescribed sheet, including the source and sink at $N/3$ separately.

## Fourier response when the inverse cutoff is removed

Fix $j$ and $0<r<1/15$. From the singular-value decomposition of $D_m$ discard the inverse terms with singular value below $\beta^{-r}$. With this prescription the original divided two-plane response on an individual fine field converges in $\mathbb E_j$-mean, uniformly on the physical four-momentum grid and over both spins, to its massive free Wilson–Maxwell response. The expected supremum of the full complex matrix difference tends to zero. The vacuum used for this statement is the normalized positive comass law. At $j=0$ the sea has the original absolute Pfaffian at this fixed negative mass.

To prove this, compare the prescribed inverse to $f(A)D_m^*$ with bounded continuous $f$ equal to $1/x$ for $x\ge a^2/4$. Their difference maps the left low singular space into the right one and has norm at most $\beta^r+C_m$ for large $N$. For any two original columns, Cauchy–Schwarz and (4) make its divided contraction $O_{m,K}(\beta^{r-1/15}(1+\log\beta)^4)$ at fixed $j$. The function $f$ is fixed independently of the cutoff. Approximate it uniformly by a real polynomial on $[0,64]$; the divided response cost is its uniform error times a bounded expected empirical squared clover divided by $g^2$.

Here are the local inputs for this comparison. In the tilted-tail argument above replace the mark by $Y_p>T$ for arbitrary $T>0$. After taking logarithms, normalizing and applying Jensen,
$$
 \frac1V\mathbb E_j\sum_{p\,\mathrm{faces}}Y_p{\bf1}_{Y_p>T}
 \le C_{s,t,m}\big[\beta^{-1/15}+j/V+1/N+e^{-(t-s)T}\big].
$$
This gives the required asymptotic uniform integrability of the divided clover square. For a bounded Lipschitz gauge-invariant test on a fixed rooted curvature patch, the pure Wilson probability that its translation average differs from the Maxwell mean by a fixed positive amount is exponentially small in $V$. This follows by applying the pure tilted pressure in the [rooted Maxwell comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/full_absolute_curvature_law.md) with the two real signs of a sufficiently small fixed tilt. The low-energy density comparison (3) and the fixed-mass pressure bound multiply this probability by at most $\exp[C_m(V\beta^{-1/15}+j+V/N)]$. On the high-energy complement the half-stiffness estimate gives an additional $\exp[-cV\sqrt\beta]$ upper bound. Thus the empirical bounded tests converge to their Maxwell means under $\mathbb E_j$ also. Use the tail bound to remove clipping of the two clovers by Cauchy–Schwarz. Transports along fixed rooted paths tend locally to their flat values in a tree frame: the unscaled squared adjoint face chords have expectation $O(1/\beta)$ and each fixed loop has a bounded plaquette filling.

At fixed polynomial degree the empirical Fourier response is a finite sum of these coefficients times phases of modulus one. Physical momenta include the seam sign on translated paths. The empirical limit follows uniformly over all momenta and spin-plane components. In the flat theory the Dirac singular values are at least $|m|>a/2$, so the limiting continuous multiplier is the full free inverse at this mass. Send the polynomial error to zero. The cutoff-free signed quotient still requires the small-singular-value terms in (2), their Pfaffian orientation, and a comparison relative to the separated current.

[Finite Wilson elimination and propagation replay](check_fixed_negative_defects.py) · [Independent analytic review](../reviews/fixed_negative_defect_scope.md)
