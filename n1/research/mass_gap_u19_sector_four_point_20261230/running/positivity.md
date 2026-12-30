# Positive energy and radial smearing

This note proves the two theory-independent inputs
[`Approximation`](Tests.lean) and [`TwoPoint`](Spectrum.lean)
on paper. The second input gives a **single** two-point
function for all spacetime positions, scales and profiles.
[Disk.lean](Disk.lean) through [Enclose.lean](Enclose.lean)
then prove the estimate on point values in Lean.

## 1. Common real-time tests

Let $f_0,f_1$ be the two positive-time Euclidean profiles
of a [`PairProfile`](Profiles.lean). Both the pair and
$(f_1^-,f_0^-,f_0,f_1)$ have strictly ordered compact
supports. Here $f^-(t,\mathbf x)=\overline{f(-t,\mathbf x)}$.
For $j=0,1$ use the separate multiplier
$$
  \widetilde H_{j,N}(k)=\chi(k/N)
       \int e^{-k_0 t-i\mathbf k\cdot\mathbf x} f_j(t,\mathbf x)\,dt\,d\mathbf x
$$
of [the product approximation](../spectral.md). Use the
conjugates in reverse order for the first two slots of the
doubled word. The proof of §§2–3 there applies verbatim to
these two rows. It only uses the spatial translation difference
to obtain the difference property of the real-time tests.
Here omit that requirement. Cut off $H_{j,N}$ itself in real
spacetime as in §4. Use one cutoff radius for both rows, large
enough for the first $N$ seminorms on each tensor product.
This gives the exact `CompactPair` property for all labels of
all theories with the indicated field and spectrum hypotheses.

In particular we can approximate the **double** in the mixture
and the **pair** in any of its sectors with the same tests. The
order of the conjugates and the adjoint on the labels give
the product $w^*w$ by [adjoint_pair](Tests.lean). No hypothesis
about averaging continued functions is required.

## 2. The common spectral representation

Use the construction of
[SECTORS §4.1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/SECTORS.md)
under `Fields` and forward spectrum. It gives a translation
invariant tempered distribution for every word and its
holomorphic continuation with the
[required boundary values](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean#L105-L123).
For one field the functional is $v(V)\int f$ by translation
invariance. For two it gives $G(V,W)$, complex bilinear
in $V,W$ since the construction is linear on the word
distribution. Off the tube extend by zero for the purpose of
the function type in Lean. This preserves bilinearity.
The holomorphy requirement only concerns the tube.

Fix $W$ and take the pair $(W^*,W)$. Its distribution in
$y-x$ is of positive type. In fact testing with
$\bar h(x)h(y)$ gives $\|\phi_W(h)\Omega\|^2$ by `field_star`.
This uses the entire vector, including the vacuum component.
By the Bochner–Schwartz theorem, in the convention of SECTORS,
the transform is a positive tempered measure $\sigma_W$.
Its support is contained in $E\ge|\mathbf p|$ by the spectrum
argument in that section. In particular on Euclidean points
at positive time separation the function is
$$
 \int e^{-E(y_0-x_0)-i\mathbf p\cdot(\mathbf y-\mathbf x)}
         \,d\sigma_W(E,\mathbf p).
 \tag{1}
$$
The normalization of the Fourier transform is included in
the measure. At fixed spacing $d>0$ push this measure forward
by $(E,\mathbf p)\mapsto(d E,d|\mathbf p|)$, and denote the
coordinates after this change by $E,p$. They obey
$0\le p\le E$. At zero spatial separation and time gap $du$,
$u>0$, the kernel in (1) is $e^{-uE}$, integrable by
temperateness. This gives `heat` in [Weights.lean](Weights.lean).

## 3. The same measure for all the profiles

The [normalized profiles](Profiles.lean) use a real, nonnegative
radial $C_c^\infty$ probability density $b$ supported in
$|z|\le r$ with $0<r\le1/16$. At dimensionless centres $h$ and
$h+g$ their physical values are
$d^{-4} b(x/d-he_0)$ and $d^{-4} b(x/d-(h+g)e_0)$.
The Jacobians cancel both $d^{-4}$ factors. Each of the two
profiles uses the same bump. The two choices of gap are
$$
      g=t+4r\quad\hbox{and}\quad g=t-4r,\qquad t=1,2.
$$
There is a positive time margin $g-2r\ge1-6r$.
In (1) the two factors involving $h$ cancel. By rotation of
the spatial integration variables alone, the direction of
$\mathbf p$ is immaterial. Project $b(z)\,dz$ to
$(z_0,z_1)$, obtaining a probability measure $\nu$ supported
in $[-r,r]^2$. Its first coordinate has mean zero. Put
$$
 Z(a,b')=\int e^{a x+b'y}\,d\nu(x,y).
$$
By rotations in the $(0,1)$ plane,
$Z(m\cos\theta,m\sin\theta)=Z(m,0)$ for real $m,\theta$.
These are exactly the data of [`Disk`](Disk.lean). No rotation
of the field theory is used here.

The first normalized profile in (1) contributes $Z(E,ip)$
apart from the centre. The second contributes $Z(-E,-ip)$.
Invariance under both axis reflections makes their product
$|Z(E,ip)|^2$. The sign of the spatial frequency chosen during
rotation does not matter. Thus the smeared reading is
$$
          \int e^{-gE}|Z(E,ip)|^2\,d\mu(E,p),             \tag{2}
$$
where $\mu$ is the same pushed-forward measure as before.
For absolute integration before the spatial rotation use the
bound $e^{-(g-2r)E}$. This justifies Fubini and proves
integrability. Equation (2) works for both gaps with the
same $\nu$. This verifies the entire `Two.spectral` field.
The proof uses only the stated properties of the test
functions and Hilbert space. In particular it applies in
each theory with the required operator clauses.

## 4. The point bound checked in Lean

For $m\ge0$, $1\le Z(m,0)\le e^{rm}$ follows from
$1+mx\le e^{mx}$, the first moment of $\nu$ and its support.
The rotation identity extends to complex angles since both
sides are entire in $\theta$. Differentiation under the integral
uses the uniform bound for the derivative on each compact
angle disc times the compact support. See
[Circle.lean](Circle.lean).

If $0\le p<E$, put $m=\sqrt{E^2-p^2}$ and choose $a$ with
$\sinh a=p/m$. Then $m\cosh a=E$. The angle $ia$ gives
$Z(E,ip)=Z(m,0)$. By continuity from larger energies this
yields on the **closed** cone
$$
               1\le |Z(E,ip)|\le e^{rE}.
$$
The case $E=p=0$ is included. See
[Timelike.lean](Timelike.lean) and [Boundary.lean](Boundary.lean).

For every $|u-t|\le r$ one therefore has
$$
  e^{-(t+4r)E}|Z|^2
       \le e^{-(t+2r)E}
       \le e^{-uE}
       \le e^{-(t-4r)E}|Z|^2.
$$
Integrate against $\mu$ to put the point value between the
two smeared readings. This is [Spectrum.bounds](Enclose.lean).
If both readings tend to the same real number along a sequence
of scales, so does **any** such point value, including a moving
one. There is no need for a derivative estimate uniform in
the scales or a majorant uniform in the sectors. The choice
of a radial spacetime profile is important. For an arbitrary
spatial bump its Fourier transform can vanish.
