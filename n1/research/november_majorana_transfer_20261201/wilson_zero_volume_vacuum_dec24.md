# Vacuum components for the joint thermal Wilson limit at fixed spacing

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana B09, D07.2–D12 and F10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [infinite (1)–(5)](wilson_zero_volume_infinite_dec24.md),
[slice §§1–2](wilson_zero_volume_slice_dec24.md)
and [transfer (1)–(6)](wilson_zero_volume_transfer_dec24.md)
through **58ea15fb8727219730b10e2452f65bfabe8d2521**.
Keep the same spacing, mass, coupling and joint subsequence.
Compare [joint sectors §§2–5](wilson_joint_vacuum_sector_dec09.md),
blob **30b741d536c376d5ed335c6ce88652e21b12a73e**,
which addresses a different limit of bounded gauge histories.
Here we include all bounded physical slice operators, their
original Grassmann insertions and their adjoints.

## 1. Conditional values of words

Let $\mathcal I$ be the invariant sigma field modulo null sets
for all four integer translations of the infinite link law
$\mathbb P$. Time reflection $\theta$ acts trivially on
$L^2(\mathcal I)$. Indeed the law is invariant under time
reflection and reflection positive for scalar gauge functions
in the positive half. To see this first take a polynomial
in finitely many links in that half with a margin from both
cuts. Use the even-period time gluing of
[reflections §3](wilson_random_reflections_dec12.md),
blob **18bf06f1fc5107f8d4afac954b0e5d38fa4f3ac8**.
The unoccupied cut convolution with temporal Haar is positive
since it is $K$ times the commuting Gauss projection. Its
square roots on the two cuts give the Hilbert–Schmidt norm
square of the half kernel with the inserted scalar. The
thermal sign gives the ordinary trace. The adjoint reverses
the order and inverts temporal links. Polarization includes
complex linear combinations. Pass on the given subsequence.
The scalar form is bounded by the product of the two ordinary
$L^2$ norms by reflection invariance. Approximate any invariant
function by local polynomials and translate the approximants
far forward in time without increasing the error. Apply the
positive form to $h-h\circ\theta$ for a real invariant $h$.
It gives $-\|h-h\circ\theta\|_2^2\ge0$. Use real and imaginary
parts. The same argument works for time reflection through
a slice since the two reflections differ by a translation
on these invariants.

First take words $X$ in the original invariant local joint
slice images with positive integer gaps, with one joint
insertion at each occupied slice. Allow leading and trailing
gaps, finite linear combinations and the identity. Denote by
$g_X(U)$ the normalized field-order Wick expression for this
word on the infinite links. It is bounded for fixed words
by infinite (4), including when its separate times are moved
apart. Put $h_X=\mathbb E_{\mathbb P}(g_X\mid\mathcal I)$.
For a reversed adjoint word,
$$
                           h_{X^\dagger}=\overline{h_X} .
$$
In fact on the good link set the spin identity of
[radial reflection (1)](wilson_radial_reflection_dec23.md)
passes to the unique inverse columns by square summability.
The reversal of each skew pair cancels its minus. Therefore
the reversed reading is the complex conjugate on reflected
links up to translation, and the assertion follows from the
reflection property above.

For separated products of two such words the error between
the full Wick expression and the product of the separate
expressions is bounded in $L^1(\mathbb P)$ by
$$
                          C_{X,Y}e^{-c r/\beta},                    \tag{1}
$$
where $r$ is the distance of the two insertion supports in
lattice units. Each term of the difference has a cross
inverse. Apply infinite (2) to that entry and infinite (4)
to all others, retaining the fixed local link multipliers.
Odd words have zero single reading. In the terms with no
cross inverse both words must be even or empty and the
two separate Pfaffians have the product sign. The argument
applies to any fixed number of groups with their minimum
separation. The error also tends to zero in $L^2$ by
boundedness. This is a Wick factorization at **fixed links**.
The link average can retain correlations of the $g_X$.

## 2. Compression to invariant vectors

Write $\Omega$ for the vacuum of transfer §1,
$U(z)$ for spatial translations by $z\in\mathbb Z^3$, and
$P$ for the joint projection on $V_\infty=1$ and $U(z)=1$
for all $z$. Spatial translations act unitarily by the
invariance of all ordered correlations, commute with the
time transfer, and fix $\Omega$. Use the averages of
$U(z)V_\infty^n$ over $|z|_\infty\le L$, $L\le n<2L$,
with uniform counting. These converge strongly to $P$ by
the mean ergodic theorem for each of the three commuting
unitaries and by spectral calculus for the positive
contraction. The corresponding averages on link functions
converge in $L^2$ to conditional expectation on $\mathcal I$,
using the four commuting unitary translations. Reversal of
the time interval in the latter average has the same limit.

For original words $X,Y,Z$,
$$
 \boxed{\begin{aligned}
  \langle P Y\Omega,P Z\Omega\rangle
       &=\mathbb E_{\mathbb P}(\overline{h_Y}h_Z),\\
  \langle P Y\Omega,X P Z\Omega\rangle
       &=\mathbb E_{\mathbb P}(\overline{h_Y}h_X h_Z) .
 \end{aligned}}                                                     \tag{2}
$$
For the second line average the left and right vectors
independently with the averages above. Their insertions
are separated from the fixed middle word by at least
$L-C_{X,Y,Z}$ steps in time on opposite sides. The ordered
trace limit is the original Wick expression by slice §2.
Use (1) and replace the two outer functions by their
translation averages on links. These converge in $L^2$ to
$\overline{h_Y}$ and $h_Z$ and their product converges in
$L^1$. The remaining bounded middle function can therefore
be replaced in the limiting integral by $h_X$. Set $X=1$
for the first line.

Take a countable collection dense in the invariant local
slice images in their finite support coefficient norms,
with adjoints, translates, all integer gaps and rational
complex combinations. Let $\mathcal J$ be generated modulo
null sets by the $h_X$ on this collection. The closure of
their linear span is all of $L^2(\mathcal J)$. Indeed any
finite product of these functions is the $L^2$ limit of
conditional readings of linear combinations of words.
Place the successive factors independently at times in
$[3iL,(3i+1)L)$ for successive positive integer labels $i$,
with independent spatial translates in $[-L,L]^3$.
Each group is bounded, and all mutual time gaps diverge.
Use (1) before conditioning, apply the four mean ergodic
averages to each factor, and use their fixed uniform bounds
to pass the product in $L^2$. Conditioning is contractive.
The same works for complex conjugates by §1. Bounded
polynomials in the countably many coordinates and their
conjugates are dense by continuous approximation on finite
products of the compact coordinate disks and exhaustion.
This proves the assertion.

By slice §1 the word vectors used here are dense in the
reconstructed space. In particular adjacent canonical
products can be approximated as **one** local joint image
or a sum thereof. Thus (2) identifies $P$'s range unitarily
with $L^2(\mathcal J)$, taking $P X\Omega$ to $h_X$ and
$\Omega$ to one. The compression $P X P$ on that range is
multiplication by $h_X$.

Let $\mathcal A$ be the separable unital operator algebra
closed in norm and adjoints generated by the represented
bounded physical slice algebra and $V_\infty$. Positive
powers of $V_\infty$ give exactly the integer gaps.
By the density just proved and
$\|PXP\|\le\|X\|$, the compression is multiplication by
a bounded $\mathcal J$-measurable function $h_X$ also for
every $X\in\mathcal A$, with $\|h_X\|_\infty\le\|X\|$.
Here norm density of the original ordered words **as
operators** follows by approximating each combined slice
in operator norm via slice §1 and telescoping, since
$\|V_\infty\|\le1$. Compression is linear, positive,
unital and preserves adjoints. Multiplication of two
compressed functions need not give the function of the
uncompressed product.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
