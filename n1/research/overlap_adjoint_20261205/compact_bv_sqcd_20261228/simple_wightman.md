# Local relativistic fields and a generating family on a time line

## 1. Scope and convention

Assume the conditional results of [Point fields](simple_operators.md), [Rotations](simple_rotations.md) and [Generation](simple_generation.md) on a common sequence. We will use the continuation $z=(i x_4,\mathbf x)$ from the Euclidean variables. Use $p\cdot z=E z^0-\mathbf p\cdot\mathbf z$, and $V_+$ for the **open** forward cone. Let $\mathcal P(\mathcal O)$ denote the graded polynomial algebra of real-time smeared fields supported in the open set $\mathcal O$, on the invariant domain $\mathcal D_\infty$. Write $\mathcal P_{\rm loc}$ for the union over bounded regions. This paper uses the conventions of [Operators sections 5–7](../overlap_schedule_operators_dec26.md) at the parent revision of Start.

We obtain positivity, temperedness, the spectrum condition, cyclicity, Poincaré covariance and graded locality on the physical space of Completed products. The vacuum vector used to construct this space is invariant. We make **no uniqueness assumption or conclusion** for it. We need only local complex continuations to prove locality, and detail them below. In addition we obtain a generating result. For **any** spatial point $\mathbf y$ and nonempty bounded open time interval $I$, use the finitely many fields through $W_G$ of Generation (1), **and all their spatial derivatives**, smeared in time within $I$ at $\mathbf y$. The span of their polynomial vectors from $\Omega$ is a core for every $(1+H)^k$. No bound on the number of derivatives is imposed here.

## 2. Tube and spectral estimates

For a list $V_1,\ldots,V_n$ form the distribution vectors and vacuum functions from Point fields (2). Their smeared products depend continuously on the Schwartz tests by successive applications of that bound, even in any fixed graph norm for the product vectors. The Schwartz kernel theorem gives tempered distributions for joint tests, also after pairing with a vector and applying a power of $1+H$ on the product. Positivity follows by taking the norm square, using the adjoint on $\mathcal D_\infty$. The same argument in time alone works at arbitrarily fixed individual spatial points.

Use independent complex **gaps** $w_1=z_1$, $w_j=z_j-z_{j-1}$ for $j>1$. With $P=(H,\mathbf P)$, put
$$
  \Psi_V(z)=e^{iP\cdot w_1}\phi_{V_1}(0)
             e^{iP\cdot w_2}\cdots e^{iP\cdot w_n}\phi_{V_n}(0)\Omega .
                                                                    \tag{1}
$$
This is holomorphic when $\operatorname{Im}w_j\in V_+$ for all $j$. In fact if $u$ is such an imaginary part,
$$
       |e^{-P\cdot u}|\le e^{-(u^0-|\mathbf u|)H}.
$$
Divide the heat in half between the two neighboring forms, using Point fields (1). At the right end a fixed amount of heat is free on $\Omega$. The result is a vector in every energy domain, analytic in these norms, with local bounds polynomial in the inverse distances to the edges of the gaps. To see analyticity in norm one can leave a third of each heat for differentiating the exponentials. The vacuum function $W_V(z)=\langle\Omega,\Psi_V(z)\rangle$ is independent of $w_1$ and needs only the gaps $j\ge2$ in the tube.

Here are details concerning the real boundary, including partly real arguments used below. Insert the dyadic bands of Point fields (8) in each gap. In a fixed band the exponentials for closed forward imaginary parts are contractions. Suppose the real components of some gaps are to be smeared, and the others have imaginary parts bounded inside $V_+$. For each real time gap in a band of index $m\ge1$, integration by parts $N$ times in that time against the **joint** test gains $(2^m-1)^{-N}$, since the generator on that band has a bounded inverse. Integrate the other real spatial variables absolutely or keep them fixed. Each of the finitely many field factors costs at most a fixed power of the larger of its neighboring band energies by Point fields (8), with the vacuum placed in band zero. Extra spatial derivatives and any fixed output energy power cost fixed powers too. The remaining interior gaps supply exponential decay. Taking $N$ large for the list gives an absolutely summable majorant in **all** band indices. This argument also applies with $w_1$ omitted for vacuum values. It proves continuity to all these distributional boundaries. For a tensor test in the individual real coordinates the result agrees with the product of Point fields (2), first with bounded spectral projections inserted and then by their convergence in every energy norm. Taking the Fourier transform in each real gap gives spectral support in $\overline V_+$ by the spectral theorem on the individual bands, then by convergence in tempered distributions. Here the Fourier transform of $e^{ip\cdot x}$ is supported at $p$.

At strictly increasing Euclidean times $0<x_{1,4}<\cdots <x_{n,4}$ the vector (1) is the reflection class of the Euclidean point word. Pair against disjoint positive words and successively use Point fields (7), splitting each positive time gap into two pieces. At each step the vector for the later word has the needed positive margin. The induction starts with $\Omega$. Equivalently take smooth profiles inside the successive slabs and use the continuous point limits of [Charges](simple_charges.md). Pairing with the vacuum and using translation invariance gives
$$
       W_V(i x_{1,4},\mathbf x_1;\ldots;i x_{n,4},\mathbf x_n)
                    = S_V(x_1,\ldots,x_n)                            \tag{2}
$$
for the separated Euclidean function at all strictly increasing Euclidean times. Pairwise distinct Euclidean points can always be rotated into a configuration of pairwise different times. By Rotations (1), (2) and graded interchange, $S$ is real analytic at every separated Euclidean configuration.

## 3. A local core

Let $\mathcal L$ consist of the line vectors of section 1 and the vacuum. They exist by Point fields (2). For any $k\ge0$ let $\chi$ be orthogonal to $(1+H)^k\mathcal L$. For each list of the generating labels, and independently for all its spatial derivatives, consider
$$
          \langle\chi,(1+H)^k\Psi_V(z)\rangle,
                         \qquad \mathbf z_j=\mathbf y .             \tag{3}
$$
Its boundary vanishes on $I^n$ by the hypothesis and density of products of smooth tests there. In gap times this open set contains an open box. It follows that (3) vanishes throughout the product of upper half planes of the time gaps.

For the last implication, smear all but one boundary time in their box intervals. The function of the remaining time is holomorphic above the real axis and has zero boundary on an interval. To recall the elementary uniqueness argument, split off its band zero, which is entire in this time. For every other band integrate in complex time $N$ times by inserting $(iH)^{-N}$ on that band. With $N$ large the band argument in section 2 gives a continuous primitive up to the interval. Include an entire primitive of the band-zero part. Its boundary is a polynomial of degree less than $N$ there by the distributional derivative identity. Subtract that polynomial and reflect the continuous zero boundary. The identity theorem followed by differentiation gives the claim. Keeping the continued variable fixed in the upper half plane, repeat for the other times. This argument uses no bound on the order of a general Euclidean coincident product.

Spatial derivatives of field labels give the derivatives in each individual $\mathbf z_j$, by the physical translation rule and Point fields (7), also on (1) by analyticity. At strictly ordered imaginary times all these derivatives of (3) therefore vanish at $(\mathbf y,\ldots,\mathbf y)$. The Taylor series in the spatial variables implies vanishing on an open set, hence at **all** real spatial configurations at those times. We have obtained orthogonality to $(1+H)^k$ applied to the ordered positive-time Euclidean point words of the generating labels.

Without the energy power those point words span a dense subspace by Generation (2), point approximation and Completed products. Strict ordering suffices since different times are dense in separated configurations, with continuity in Hilbert norm. The span is invariant under $e^{-sH}$ for $s>0$, so it is a core for $(1+H)^k$ by heat approximation. Thus $\chi=0$. This proves the claimed core property for $\mathcal L$. It also implies that $\mathcal P(\mathcal O)\Omega$ is a core for every energy power for **any** nonempty open region, already using only the finitely many undifferentiated generating fields. Choose a small time cylinder in the region, take a spatial approximate identity inside it, and transfer all spatial derivatives to that smooth test. The convergence in every energy norm for products is proved in Point fields section 4. A single collection of vectors is consequently dense in $\mathcal D_\infty$ with its graph topology, since finitely many required seminorms are dominated by their largest one.

This result is about cyclicity and graph approximation. It does not state that the algebra of bounded operators associated to one time line determines the fields in a spatial region by a bounded inverse.

## 4. Covariance

The finite Euclidean label representation from [Translations](simple_translations.md) has Lie algebra generators $\Sigma_{\rho\sigma}$. We use the action on **labels**, as opposed to the inverse action on indexed components. It has the physical $2\pi$ sign by Translations (14). On every finite top the matrices $\Sigma_{ij}$ for spatial rotations and $-i\Sigma_{4j}$ for boosts integrate to a representation $D$ of $SL(2,\mathbb C)$ by the Lie brackets and simple connectedness. In the plane of time and $x_j$ our real boost of rapidity $\beta$ has
$$
       (t',x'_j)=(t\cosh\beta-x_j\sinh\beta,\
                                  x_j\cosh\beta-t\sinh\beta).
$$
It comes from the Euclidean rotation $A_{4j}$ through angle $-i\beta$ in the continued coordinates. Reflection $\theta$ is antilinear and intertwines the spatial generators with themselves and $\Sigma_{4j}$ with $-\Sigma_{4j}$ by Rotations section 1. Therefore $D(g)$ commutes with the adjoint on labels.

For the vacuum function the infinitesimal rotation law on separated Euclidean configurations follows from (2) and Rotations (1). Its continuation has linear coordinate coefficients. Vanishing on the open part of the Euclidean real form with ordered times implies vanishing throughout the connected tube. Multiply by $-i$ in the indicated planes for the boost identities. Since the real Lorentz transformations preserve the tube and are connected in the proper orthochronous component, integration gives
$$
                         W_{D(g)V}(gz)=W_V(z)                      \tag{4}
$$
for the common action on all the arguments and labels. It passes to the boundary as in section 2. The same infinitesimal identity permits complex boosts for as long as the path stays within the tube, by differentiating along that path with the matrix exponentials.

On the dense polynomial vectors of section 3 define $U(g)$ by transforming all labels and tests as in (4) and keeping $\Omega$ fixed. Its isometry follows by (4) and the relation with reflection. It extends to a unitary with inverse $U(g^{-1})$, strongly continuous by the test bounds and density. Including translations gives the representation of the covered Poincaré group, with
$$
    U(g)\phi_V(f)U(g)^{-1}=\phi_{D(g)V}(f\circ g^{-1})
                              \quad\hbox{on }\mathcal D_\infty .    \tag{5}
$$
Here $D$ is trivial on translations. The translation unitary is the given spectral one by Point fields (2). Conjugating the translation law shows that $U(g)^{-1}HU(g)$ is the corresponding linear combination of $H,\mathbf P$, hence is bounded above by $e^{|\beta|}H$ for boost size $|\beta|$, by the cone. These are commuting spectral multipliers. Thus $U(g)$ preserves $\mathcal D_\infty$ continuously, and (5), first on the polynomial core, follows there by (2) of Point fields.

On the four local odd maps the commutator with rotation is the spin action in Translations (5). The orbital derivative commutes with a constant charge by translation covariance, so the same commutator holds with $\Sigma$ on the single-field label spaces. Continue that intertwining relation using $-i\Sigma_{4j}$ and exponentiate. By Point fields (10), $U(g)Q U(g)^{-1}$ and the corresponding spin transform of the charge have identical graded action on all smeared fields on $\mathcal D_\infty$. Both kill $\Omega$. Applying them to the polynomial core and using the energy bound proves equality there and on $\mathcal D_\infty$. For closed charges the right side is understood as the closure of the spin combination on this common core. In fact the conjugated operator has that core by (5) and Charges section 5, so the closure is exactly it. This avoids a domain assertion for an arbitrary unclosed sum of unbounded operators.

## 5. Graded locality by local continuation

We give a version of the adjacent exchange argument of Operators section 6 using only small complex boosts near a real spacelike difference. For $j,j+1$ in a vacuum word let $\pi$ transpose them. Denote the two holomorphic functions by $W$ and $W^\pi$, the latter evaluated in the exchanged order with factor $(-1)^{|V_j||V_{j+1}|}$. Write $\xi=z_{j+1}-z_j$. Consider
$$
    \mathcal A=\{z:\ \xi\text{ real spacelike},\
          \operatorname{Im}(z_{a+1}-z_a)\in V_+\text{ for }a\ne j\}. \tag{6}
$$
This is connected by taking gaps as coordinates, since the real spacelike vectors form a connected set in four dimensions. On $\mathcal A$ the other gaps in the exchanged order also have imaginary parts in $V_+$, since any changed one differs by addition of $\xi$.

At $z^0\in\mathcal A$ choose a spatial unit vector $\mathbf n$ with $\mathbf n\cdot\boldsymbol\xi^0>|\xi^{0,{\rm time}}|$. Use the boost in this direction with $\beta=-i\alpha$. At $\alpha=0$ the derivative of $\operatorname{Im}(\Lambda_{-i\alpha}\xi)$ is
$(\mathbf n\cdot\boldsymbol\xi^0,\xi^{0,{\rm time}}\mathbf n)$, strictly future timelike. It remains so for a short interval and all complex points in a neighborhood of $z^0$. The other gaps stay strictly in the tube by openness. For a fixed sufficiently small positive $\alpha_0$, after decreasing the neighborhood, the transform of every point of it at $\alpha_0$ lies in the ordered tube. Thus
$$
           W_{D(\Lambda_{-i\alpha_0})V}(\Lambda_{-i\alpha_0}z)
$$
defines a holomorphic function there. On the part of the original tube in this neighborhood the whole path stays inside, by the future-timelike derivative and convexity of the cone. It is therefore the original $W$ there by section 4. This defines a unique continuation germ at $z^0$. For $W^\pi$ use $-\alpha_0$ with the opposite gap. Along $\mathcal A$ these local germs for each order are compatible on overlapping neighborhoods near any common point, since the original tube for that order meets every neighborhood of the point in an open set. There is no need here for a single-valued continuation around an arbitrary loop in the complex Lorentz group.

At Euclidean points with strictly increasing times except for these two equal times and different spatial positions the two germs agree. Indeed the two imaginary boosts are real Euclidean rotations putting nearby Euclidean points into their respective strict orders. Equations (2), Rotations (1) and graded permutation of the separated functions identify them on an open part of the Euclidean real form. Thus they agree as holomorphic germs, first there and then along all of $\mathcal A$ by connectedness and the identity theorem.

Now keep all spectators at ordered Euclidean points, those before the pair at negative times and those after it at positive times. Put the pair at real spacelike separated points. The germs just proved equal have the distributional boundary values of the two real products between the corresponding Euclidean word vectors, by the band argument of section 2. In particular one can approach by adding a small future imaginary gap to the real pair, leaving a strict margin to all other gaps, in each of the respective orders. Equality holds on every such open spacelike set. These spectator vectors span a core for all energy powers by section 3 and reflection. Using Point fields (2) twice and extending from the core proves
$$
    \phi_V(f)\phi_W(g)-(-1)^{|V||W|}\phi_W(g)\phi_V(f)=0
                                           \quad\text{on }\mathcal D_\infty \tag{7}
$$
for spacelike separated supports. It applies also to the time-line restrictions with spacelike separated compact supports by spatial approximation. This is graded operator locality on the indicated domain. No step inferred strong commutation of arbitrary self-adjoint extensions from commutation on a core.

The spanning family used here need not be an efficient one for a given group. Its purpose is to display what follows from a *finite* bound on color generators, without assuming that a tensor odd under an outer automorphism can be produced by metric contractions.

[Finite checks](check_simple_wightman.py) test the continuation directions, the adjacent gaps with spectators, the double-cover signs and the finite spatial jet interpolation used to illustrate the generating statement.
