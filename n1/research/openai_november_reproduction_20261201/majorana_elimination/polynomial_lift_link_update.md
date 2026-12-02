# Updating one fine link in the finite-range Majorana proposal

Wilson–Majorana B08/C14, [Issue 107][issue]. Li Botao, human operator. OpenAI Codex derived the update for the [positive polynomial proposal][lift], input [f1e42e3c][input]. The massive-QCD [marked density][qcd] and the chiral SU(5) [normalized reading][su5] specify which numerator and partition to transport.

Fix all links except one, with original value $q_*$ and proposed value $q$ in fundamental $SU(2)$. Let $D=2(k-1)$ be the polynomial degree in the preceding construction. Denote its full auxiliary spacetime matrix at $q_*$ by $A_*$. Its ordinary positive Pfaffian is $p_{\rm aux}(q_*)$. The update needs only the compression of $A_*^{-1}$ to a space of dimension at most $24D$ for a spatial link or 24 for a temporal link. The bound is independent of the lattice volume. Computing that initial inverse on the specified vectors still uses the full auxiliary matrix.

Let $E$ be the span of the four spin and three color directions at both link endpoints. Both the original Wilson hop change and, for a spatial link, the change of the spatial half-Laplacian $W_s$ have rows and columns supported on $E$. With $W_s$ evaluated at $q_*$, take the span of $W_s^j E$ for $0\le j<D$. The difference of the $l$th powers at two link values telescopes with old powers on the left, $W_s^j(W'_s-W_s)(W'_s)^{l-1-j}$. Its range belongs to that span for $l\le D$. The polynomial shift is selfadjoint at both real fields, so its change has the same domain support. The general Wilson hop need not be selfadjoint but has both supports in $E$. At a temporal link the spatial polynomial stays fixed and the space reduces to $E$. Write $J$ for an isometric inclusion of the resulting space, $\Delta=A(q)-A_*$ and $\Delta_J=J^\dagger\Delta J$. Sylvester's determinant identity gives the exact positive ratio
$$
 \frac{p_{\rm aux}(q)}{p_{\rm aux}(q_*)}
 =\sqrt{\det[I+\Delta_J J^\dagger A_*^{-1}J]} .                       \tag{1}
$$
The charge matrix cancels from the determinant ratio. The positive root is fixed by the all-field accretivity proved in [the lift calculation][lift].

## Polynomial degree along a link

Along $q=q_*\exp(uJ_0)$, let the generator $J_0$ give unit angular speed in the adjoint rotation, and write $z=e^{iu}$. Each occurrence of the rotation is a sum of constant, $z$ and $z^{-1}$ terms. The last two coefficients each have complex color rank one. This also applies to the transpose rotation in the reverse hop, with the opposite color projection. The spatial hop coefficient of $z$ has range of dimension at most eight, four spins on one color line at each endpoint. The Wilson coefficient has the same endpoint color lines and only two projected spin directions at each endpoint, hence rank at most four.

Write $R(x)=\sum_{j=0}^D r_j x^j$ for the spatial polynomial. Linearize $D_m+R(W_s)$ on $D$ copies of the space. The last $D-1$ block rows impose $v_j-W_s v_{j-1}=0$ for $1\le j<D$. The first block row reads
$$
 (D_m+r_0 I)v_0+
 \sum_{\substack{1\le j<D\\\mathrm{polynomial\ powers}}}r_jv_j+
 r_D W_s v_{D-1}.
$$
Eliminating the unit blocks recovers $D_m+R(W_s)$ with identical determinant. On a spatial link the coefficient of $z$ in this enlarged matrix has rank at most $8D$: the Wilson contribution in the top row stays in the same eight endpoint directions as the $W_s$ contribution. The other $D-1$ rows each see just one $W_s$. The bound applies to $z^{-1}$ too. In determinant multilinearity, more columns from a Laurent coefficient than its rank give zero. The extreme exponents of the determinant therefore have absolute value at most $8D$ on a spatial link and four on a temporal link. The Pfaffian is itself a Laurent polynomial since the charge matrix makes the auxiliary stencil skew. Its square is the determinant up to a constant. Its largest harmonic order is at most $4D$ in space and two in time.

These bounds hold for every initial link and every rotation axis. As a polynomial in the fundamental entries the auxiliary Pfaffian belongs to a finite sum of representation spaces. Left convolution with the character projection onto a single spin commutes with all right rotations, preserving the harmonic bound. If a nonzero component had spin above that bound, take its right highest-weight vector along a rotated axis. The orbit of that vector spans the irreducible representation, so some rotation and some left translate detect the forbidden harmonic. The auxiliary Pfaffian is even under the fundamental center, hence only integer spins occur. Spin $j$ has fundamental matrix coefficients in the symmetric tensor power of degree $2j$. Thus on the quaternion sphere the auxiliary Pfaffian is represented by a polynomial of degree at most $8D$ in space and four in time.

## The original marked conditional and a reversible update

For this fixed exterior let $d\nu_s$ be the pure Wilson one-link conditional, with aligned radial quaternion coordinate $x$ and staple strength $s$. Its radial measure is proportional to $e^{s x}\sqrt{1-x^2}\,dx$ on $[-1,1]$. The other three quaternion coordinates are $\sqrt{1-x^2}$ times a unit vector on the uniform two-sphere. Let $C_m$ be any of the original undivided one-history Ward readings. Even on a singular field it is a polynomial of fundamental degree at most six on this link, by the [two hopping copies and clover degree bound][degree]. Under the auxiliary conditional the exact signed estimator satisfies
$$
 \mathbb E_{\rm aux}\!\left[\left.\frac{C_m}{p_{\rm aux}}\right|
       {\rm exterior}\right]
       =\frac{\int C_m\,d\nu_s}{\int p_{\rm aux}\,d\nu_s}.              \tag{2}
$$
For the original two-history determinant condition one link in each history. The numerator in (2) becomes the double $\nu_s\otimes\nu_{s'}$ integral of its undivided kernel and the denominator becomes the product of the two auxiliary integrals. Restoring $(Z_{\rm aux}/Z_m)^2$ gives the original signed-vacuum units. Under the actual positive proposal, replacing the estimator by this conditional expectation contracts its second moment by Jensen and preserves its mean. It does not require dividing by a valence Pfaffian.

There is an exact finite positive quadrature for (2). Choose $L=\max(6,8D)$ in space and $L=6$ in time. On the two-sphere take $L+1$ equally spaced azimuths and a Gauss–Legendre rule of $\lceil(L+1)/2\rceil$ nodes in the polar cosine. The azimuthal average is exact for all harmonics of order at most $L$. A surviving Cartesian monomial has even total transverse degree and becomes a polynomial of degree at most $L$ in the polar cosine. The sphere average kills every odd total power of the vector directions by inversion. Thus the radial average that remains for a quaternion polynomial of degree at most $L$ is a polynomial of degree at most $L$ in $x$. Use a Gauss rule of $\lceil(L+1)/2\rceil$ nodes for the stated *staple-dependent* radial measure. This gives at most $(L+1)\lceil(L+1)/2\rceil^2$ positive nodes even at zero staple. For the original numerator alone the degree-six rule suffices. A numerical enclosure obtained with these rules needs certified nodes, weights and sampled coefficients.

A single-link independence Metropolis step can instead propose directly from $\nu_s$ and accept the lesser of one and (1). The ratio is evaluated in the fixed compressed space for that exterior. Reversibility follows from the symmetric accepted flux proportional to $\min(p_{\rm aux}(q),p_{\rm aux}(q'))d\nu_s(q)d\nu_s(q')$. By [the uniform one-link force][lift], the normalized positive conditional density relative to $\nu_s$ lies between $e^{-C}$ and $e^C$ on the running strip. The transition probability therefore dominates $e^{-C}$ times that whole conditional probability at every starting link. Under conditional stationarity the exact rejection probability is
$$
 \frac{\mathbb E_{\nu_s\otimes\nu_s}
 |p_{\rm aux}(q)-p_{\rm aux}(q')|}{2\mathbb E_{\nu_s}p_{\rm aux}}
 \le \frac{C}{\sqrt{1+s}}.
$$
For $s\ge1$ divide by the density at the aligned identity and apply its Lipschitz bound and the first angular moment of $\nu_s$. Enlarge the constant on $s\le1$. These are one-link mixing and variance bounds. The integrated sign of the two-history numerator still needs control on the distribution of the exteriors.

[Finite-field replay](check_polynomial_lift_link.py) uses the original four Wilson spin matrices, three adjoint colors, periodic space on $3\times1\times1$ and antiperiodic time of length three. It tests the full Pfaffian and the compressed determinant at 128 rotations of one spatial and one temporal link for each of $k=2,3$, using exact arithmetic modulo 769. The spatial extremal orders are exactly $8,16$, and both temporal extremal orders are exactly two. These degrees occur also in characteristic zero on this torus. Indeed the input rotations are algebraic real-axis rotations by integer multiples of $2\pi/128$. Send their primitive complex 128th root to the order-128 element in $\mathbb F_{769}$, and $i$ to its 32nd power. All input denominators, including 128 for Fourier inversion, remain invertible. A nonzero reduced extremal Fourier coefficient therefore comes from a nonzero coefficient of the real-link Pfaffian. There is no alias at those orders by the degree bound just proved. This small torus tests the link algebra. OpenAI Codex internal reviewer `scope_review` checked the fixed update space and conditional integration, supplied the rank bounds $8D$ and four in the Horner matrix, and proposed the finite-field replay.

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f1e42e3c
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[lift]: polynomial_spatial_lift.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[degree]: conditional_ward_envelope.md
