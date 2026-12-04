# The two clover sources on the exterior of the calibrated Ward zero

Wilson–Majorana B08.3.3, [issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107), input [f534c5b8](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f534c5b8). Keep the [November QCD integrated insertion](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21) and the [chiral SU(5) normalization on the same histories](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77). The following estimate concerns the original four-leaf insertions on the two gauge histories.

At a site use the three real color coefficients of $F_{\mu\nu}$ in the generators $-i\sigma_j/2$, where $\sigma_j$ are the Pauli matrices. With a rooted oriented leaf written $q-i\sigma_j w^j$, these coefficients are one half the sum of its four imaginary vectors. Build the two columns $E=(F_{01},F_{02},F_{03})$ and $B=(F_{23},F_{31},F_{12})$ in the ordered spatial directions and the invariant Euclidean color metric. Use $\operatorname{Gram}(E,B)$ for their real two-by-two Gram. The second local test uses the same six clovers separately, with $n$ a unit color vector. [Source normalization](four_leaf_electric_clover.md)

Let $F$ denote a nonzero original undivided vacuum, clover row or two-history Ward contrast and $\Pr_{|F|}$ the probability with density proportional to its absolute value times the Wilson weight. Its degree in any one fundamental link quaternion is at most five, including after origin averages. At $N=3t\ge36$, $\beta=4\log N$, both estimates below hold conditionally on the exterior of the six specified links at the site, whenever the conditional normalizer is positive. The constant is independent of the exterior, bare mass, contrast coefficients and cutoff. For $0<\epsilon\le1$,
$$
\begin{aligned}
 \Pr_{|F|}\left((1+\beta)\lambda_{\min}\operatorname{Gram}(E,B)\le\epsilon^2
                 \mid\mathrm{exterior}\right)&\le C\epsilon^5,\\
 \Pr_{|F|}\left((1+\beta)\min_{|n|=1}
   \sum_{\substack{\mu<\nu\\\mathrm{clover\ planes}}}|F_{\mu\nu}\times n|^2
                   \le\epsilon^2\mid\mathrm{exterior}\right)&\le C\epsilon^5 .
\end{aligned} \tag{1}
$$
If the event on each left side also requires the six selected leaves to have $|q|\ge1/2$, the powers improve to eight and ten, respectively. This is an intersection inside the conditional probability.

## A shifted clover under one link integration

In each plane $\mu<\nu$ use the positive $\nu$-link based at $x+\hat\mu$ in its forward leaf. Among the 24 leaves based at $x$ this link occurs there alone. Reversing the $(1,3)$ plane to $(3,1)$ changes only its clover sign. Conditional on all other links, the one clover being tested is a fixed vector plus or minus one half the imaginary part of a single quaternion. The map from the free link to that quaternion is a Haar isometry, including inversion. By the [absolute polynomial estimate](marked_kinetic_lower_tail.md#conditioning-on-the-tree-and-the-original-marked-links) its conditional density is at most $C(1+s)^{3/2}\exp[-s(1-u\cdot u_*)/2]$ on the unit three-sphere, where $u_*$ is the transformed staple maximizer and $0\le s\le6\beta$.

Project onto any real two-plane perpendicular to $u_*$ in quaternion space. The Haar image is uniform on the unit disk and its conditional fiber is a uniform circle. At disk point $y$ the scalar $u\cdot u_*$ on the fiber has the form $\sqrt{1-|y|^2}\cos\theta$. For $\sqrt{1-|y|^2}\ge1/2$ use $1-\cos\theta\ge2\theta^2/\pi^2$ on $[-\pi,\pi]$ and $1-\sqrt{1-|y|^2}\ge |y|^2/2$. For the remaining disk use $1-u\cdot u_*\ge1/2$. The resulting planar density is at most $C(1+s)e^{-c s |y|^2}$. Integrating one coordinate bounds a one-dimensional projection perpendicular to $u_*$ by $C\sqrt{1+s}$.

Put $r=\epsilon/\sqrt{1+\beta}$. For a given center, membership of a clover in its radius-$r$ ball therefore costs at most $C\epsilon^2$. Use two imaginary directions perpendicular to $u_*$. For a given affine color line, membership within $r$ costs at most $C\epsilon$. Its two-dimensional imaginary normal plane contains at least one direction perpendicular to $u_*$. Both bounds allow arbitrary fixed offsets and constant multiples of $r$.

On $|q|\ge1/2$ the two charts for $u=(q,w)$ over its three imaginary coordinates $w$ have Haar Jacobian bounded by a constant. Also $1-u\cdot u_*=|u-u_*|^2/2\ge|w-w_*|^2/2$, where $w_*$ is the imaginary part of $u_*$. Integrating this three-dimensional Gaussian bound over a ball or an infinite cylinder of radius $2r$ gives $C\epsilon^3$ and $C\epsilon^2$, respectively. At $s\le1$ use the bounded support for the axial integral.

## The two rank tests

If the smaller singular value of the matrix with columns $E,B$ is at most $r$, some unit pair of real coefficients gives a combination of norm at most $r$. Divide by the larger absolute coefficient. In one of two orders there are columns $A,D$ and a real $z$, $|z|\le1$, such that $|D-zA|\le\sqrt2 r$. Choose an index $j$ for which $|A_j|$ is largest among its three color blocks. The case $A=0$ is Haar-null by the one-clover ball bound. Fix the private links of $A$ and condition first on the private link of $D_j$. Necessarily $D_j$ lies within $\sqrt2 r$ of the line through $A_j$. Write $z_0=(A_j\cdot D_j)/|A_j|^2$. Then the other two blocks each satisfy
$$
 |D_i-z_0 A_i|\le \sqrt2 r+\sqrt2 r\,|A_i|/|A_j|\le2\sqrt2 r .
$$
Integrate the two ball tests in sequence, leaving the line test for the final integration over $D_j$. Conditional laws can couple all six links. Each bound is uniform in the other links and each surviving test omits the link just integrated. Summing the six choices gives the first inequality and, on the restricted charts, the powers $2+3+3=8$.

For the second test choose a largest clover in norm and fix its private link. Orient the minimizing unit vector toward this clover. Replacing the minimizing vector by the largest clover's unit axis changes the cross product with any other clover by at most $\sqrt2 r$. This follows from the chord bound by $\sqrt2$ times the sine of the angle and the maximal norm choice. The other five clovers must each lie within $(1+\sqrt2)r$ of the chosen line. Five successive one-link integrations and the six choices prove (1), with power ten on the restricted charts.

## The two original sign masses on the exterior

Fix $D>0$. In each history retain configurations on which, on **every time slice**, at least half the roots in each spatial residue class modulo three pass both local tests (both quantities in (1) exceed $\epsilon_D^2$). Here $\epsilon_D>0$ is a constant chosen below. This event is gauge and translation invariant, measurable and mass independent. Distinct roots in one such class have disjoint clover supports. For any $j$ of the $M=(N/3)^3$ roots on a given slice, their simultaneous failure thus has probability at most $(2C\epsilon_D^5)^j$ by (1) and iterated conditioning. Taking the union over subsets, classes, time sheets and both histories bounds the excluded probability in **each** absolute marked law by
$$
 54N\,2^M(2C\epsilon_D^5)^{M/2}\le e^{-2DN^3}
$$
for sufficiently small fixed $\epsilon_D$ and all large $N$. The same bound applies to the one-history absolute vacuum. No independence assumption on the gauge fields enters.

Let $M_\pm$ be the two integrals of the positive and negative parts of the original fixed-probe numerator kernel, and $M_\pm^{\rm kept}$ their restrictions to the retained pair. These have the same mass and stiffness, with the physical time $t=N/3$. The [fixed-probe sign comparison](fixed_probe_ward_center_signs.md) gives $M_\pm\ge(M_++M_-)/(1+\cosh(32\beta))$. Consequently, throughout the bare cap, including either endpoint,
$$
 0\le M_\pm-M_\pm^{\rm kept}\le e^{-DN^3}M_\pm . \tag{2}
$$
The same result applies to every real unit numerator–denominator contrast with nonzero absolute integral. Translation invariance gives the original signed mean with the fixed probe or the independently averaged origins.

On the strip $-b/\beta\le m\le C_0/\beta$ inside the cap, $0<b<77/100$, the [clipped partition estimate](all_period_clipped_normalization.md) gives $Z_{\rm clip}/Z_m\le2$ for all sufficiently large cutoffs. The absolute mass of a clover row divided by $Z_m$ is polynomial in $N$, since the two-leg cofactor is bounded by the clipped weight times the row norms divided by a clipping threshold at least $c_b/\beta$. This also bounds the two-history absolute mass in $Z_m^2$ units. Removing the bad histories costs at most $e^{-DN^3}$ in these units after increasing $D$ in the choice of $\epsilon_D$. The retained signed partition is positive and replacing $Z_m^2$ by its square in the retained readings has the same error. The [minimum current-Wronskian bound](physical_clock_signed_low_overlap.md) costs $\exp[O(N)]$ on division, so this conclusion also holds in the physical Wronskian units after increasing $D$.

In particular at $m=-12/(25\beta)$ the [calibrated zero event](ward_running_magnetic_root.md) is excluded. In its tree gauge every link is within transverse distance $O(d^5/\sqrt N)$ of the Cartan circle, $d=12/(25\beta)$. Each four-link product, every fundamental lift and hence each clover has a component perpendicular to the transported Cartan axis of at most $C d^5/\sqrt N$. This violates the second retention test at every root for all sufficiently large $N$. Equation (2) controls both opposing exterior weights individually. Their ordering, which determines the unrestricted signed numerator, remains open.

## A positive spatial restriction at every disjoint clock

There is a second choice of the retained event for which the restricted measure itself has the physical positive transfer representation. On a single spatial slice apply the common-axis test to $F_{23},F_{31},F_{12}$ alone. The largest clover fixes the axis and the other two give a conditional failure probability at most $C\epsilon^2$ by the same proof. Let $B$ in this paragraph denote the indicator that at least half of each of the 27 spatial residue classes passes this magnetic test. Its product over the time slices has the same bound (2), with a smaller choice of $\epsilon_D$ if necessary. It still excludes the entire calibrated event.

Use the [canonical gauge–Fock transfer](ward_signed_axis_insertion.md#signed-comparison). In the electric representation $T=K_\beta^{1/2} A K_\beta^{1/2}$, where $K_\beta$ is the positive kinetic operator and $A$ is the spatial gauge–Fock density, replace $A$ by $BA$. The spatial multiplier $B$ commutes with $A$ and with the gauge projection. Equivalently, in the spatial representation the transfer is $B A^{1/2}K_\beta A^{1/2} B$, which is positive. Kernel composition gives exactly the product of the indicators around the periodic circle with the original thermal fermion seam. In each complete current insertion put the same multiplier on the intermediate spatial slices before composing its open kernel. This includes both adjacent electric steps. Time reflection exchanges this kernel with its original spin adjoint since the multiplier is real and identical on all slices. The disjoint electric–magnetic spin matrices have their positive thermal Gram expansion in this restriction, with its own nonzero partition. On the running strip positivity of that partition also follows from the signed error estimate above.

Write $G_\sigma(j)$ for the original vacuum-normalized two-current Gram in spin $\sigma$ at separation $j$, and $\mathcal W(j)$ for its two-history current Wronskian in squared vacuum units. Use a superscript $B$ for the restricted quantities. Uniformly on the preceding running strip, for every $D>0$ the spatial cutoff can be chosen so that, for all sufficiently large $N$,
$$
 (1-e^{-DN^3})G_\sigma(j)\preceq G_\sigma^B(j)\preceq(1+e^{-DN^3})G_\sigma(j)
 \tag{3}
$$
at every disjoint separation. The same two inequalities hold for $\mathcal W^B(j)$ relative to $\mathcal W(j)$ at $j<N/2$ with both neighboring cuts disjoint. At an integer midpoint both Wronskians vanish by the thermal reflection identity. The order in (3) means positivity of the difference as a quadratic form on the physical source plane.

Indeed the absolute error in every entry is bounded by a polynomial in $N$ times the excluded probability estimate, using the clipped norm of the full cofactor as above. Apply (1) with the actual polynomial at the separation in question; its degree stays bounded on disjoint cuts. Each Wronskian entry is a fixed sum of products of the original spin entries and centered differences. In the [opposite thermal bands](full_spatial_physical_clock.md#oppositely-oriented-bands-in-the-physical-wronskian) at $R=2\lfloor c_*\beta^{1/64}/2\rfloor$, the forward energies in $[1/(8R),32/R]$ carry at least $c g^2 R^{-8}I$ in each spin, where $g^2=4/\beta$. Changing from $R$ to any disjoint $j$ costs at most the factor $e^{-32N/R}$ in this lower bound. The two opposite bands in the positive Wronskian pair expansion at $j<N/2$ have relative multiplier at least
$$
 2\sinh[1/(8R)]\,\left(1-e^{-(N-2j)/(4R)}\right)\ge c R^{-2}.
$$
Their tensor product gives $\lambda_{\min}\mathcal W(j)\ge c g^4 R^{-18} e^{-64N/R}$. Dividing the entry errors by these lower bounds and allowing slack in the choice of $\epsilon_D$ proves (3) and its Wronskian version. This control covers all source directions on the same signed histories.

The spatial restriction also controls mass derivatives with its **own** signed normalization. For any fixed $D,L>0$ choose $\epsilon$ sufficiently small depending on both. If $\mathcal O$ is a vacuum-normalized clover row or either two-history determinant and $\mathcal O^B$ its restricted reading, then on the real running strip,
$$
 \max_{\substack{0\le j\le L N^3/\log N\\\mathrm{mass\ derivative\ orders}}}
 \big|\partial_m^j(\mathcal O^B-\mathcal O)\big|\le e^{-DN^3}. \tag{4}
$$
To prove this, keep the same slice indicator at complex mass $m+w$ with $|w|\le a/(48V)$, $V=N^4$, $a=\max(c_b/\beta,m)$. The one-link absolute-polynomial estimate applies also to a complex mark (alternatively split its real and imaginary parts). Every coefficient still has the same link degree. By the [mass-disk estimates](two_arc_ward_mass_derivatives.md) the clipped weight per history increases by at most $\exp(6V|w|/a)$ and $|Z_{m+w}/Z_m-1|<1/2$. Each absolute undivided integral in units of its real vacuum is therefore polynomially bounded on the disk. The lost absolute integrals there, including the lost vacuum, are at most a polynomial times $e^{-D'N^3}$ for arbitrarily fixed $D'$ on choosing $\epsilon$. The restricted partition is then bounded below in modulus by $Z_m/3$. Subtracting the two normalized fractions gives the same exponential accuracy throughout the disk. Cauchy's formula costs $j!(48V/a)^j$, whose logarithm is at most $(7+o(1))L N^3$ in the stated range. Increasing $D'$ proves (4). Differentiation here varies the bare mass at fixed coupling.

At a fixed site of the unrestricted vacuum on this strip, the signed expectation of **each** nonnegative local quantity in (1) before multiplication by $1+\beta$ is at least $c/(1+\beta)$. Fix $\epsilon$ so that $C\epsilon^5\le1/2$. Its absolute-vacuum mean is at least $\epsilon^2/[2(1+\beta)]$. Both unscaled quantities are bounded by a constant from the four unit quaternions. Subtracting the negative Pfaffian part in signed vacuum units costs at most that constant times $Z_{\rm abs}/Z_m-1=O(e^{-c_b'\beta^2})$ by the clipping theorem. The sign of the separated two-history Ward numerator still depends on the transported electric–magnetic entries.

Li Botao, human operator. OpenAI Codex, derivation. Internal OpenAI Codex reviewer `transfer_review` independently checked both local probability bounds, the source and vacuum normalization, and the spatial-slice transfer with its comparison across disjoint clocks. [Finite incidence and rank checks](check_ward_exterior_clover_rank.py)
