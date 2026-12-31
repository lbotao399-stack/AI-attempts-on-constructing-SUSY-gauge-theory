# Two interfaces at positive residual mass

Let $W=(W_x)$ be a finite family in the positive half of an
even box. The [strict domain](StrictPairs.lean) requires a
margin $\delta>0$ from the coordinate plane and the outer faces,
separation within each word and labels from the prescribed
generators. Empty words are permitted. The reflected word includes
the reversal of the marks. Euclidean axis $\mu$ corresponds to
lattice axis $\alpha=\mu-1$ in `Fin 4`.

## The part of the comparison that needs a sign

Use the [placed insertions](PlacedForm.lean) $P_{xy}$ for the
reflected pairs. They include the original scalar terms. Write
$H_{xy}(U)$ for the heat reading at mass $m$ including its
trace correction, and $H_\varnothing(U)$ for the same vacuum.
Let $B_j^E$ be the [two-interface trace](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/README.md) of
range $j$. The two interfaces are the reflection cut and the
periodic seam. For the surface $S$ define
$$
 I_t(H,L)=\int g_\beta(U)e^{t S(U)}H(U)L(U)\,dU,\quad
 Z_t=I_t(H_\varnothing,1),\quad
 Q_t(x,y)=I_t(H_{xy},1)/Z_t .
$$
The mark $L$ is any continuous real function on configurations.
The real signed response for one direction $c$ is
$$
 F_c(L)=\operatorname{Re}\sum_{x,y}\bar c_x c_y\int_0^1
 \left(\frac{I_t(H_{xy},L)}{Z_t}
 -Q_t(x,y)\frac{I_t(H_\varnothing,L)}{Z_t}\right)dt .
$$
This is [signedMass](Along.lean). It includes the derivative of the
denominator. The [vacuum is positive](SoftPath.lean) throughout
the path. There is no division by a pointwise Grassmann integral.
The [real linearity](SignedProbe.lean) includes annihilation of
constant marks.

The [integrated derivative](Along.lean) gives
$F_c(S)=\operatorname{Re}c^*(Q_1-Q_0)c$. The scaled positive-end
representation gives [positive semidefiniteness at one](PositiveEnd.lean).
[Reality along the whole path](RealResponse.lean) separately
controls the imaginary part. Thus an **upper bound** on $F_c(S)$
is enough to bound the negative part at zero.

## The precise missing estimate

For $w_j=[z^j]\sqrt{1-7z/8}$ and $1\le j\le d$ set
$h_j=-\sum_{i=0}^{d-j} w_{i+j}w_i$.
The [autocorrelation calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/boundary.md) gives
$h_j\ge0$, $\sum_{j=1}^d(j+1)h_j\le4$ and
$$
 F_c(S)=-4u\sum_{j=1}^d h_j F_c(B_j^E).
$$

[FaceEstimate](MassDeficit.lean) asks for the following. At the
given period, for each direction $c$, there are arbitrarily large
integers $\ell$ for which some $C\ge0$ and $\epsilon>0$ work on
an eventual cutoff tail. Put $u=\ell\log(1/a)$ and
$d=\lceil16u\rceil+1$. On that tail require **simultaneously**
$$
 F_c(B_j^E)\ \ge\ -4(j+1)n^3 C a^3 a^\epsilon ,
 \qquad 1\le j\le d .
$$
This is a lower bound because the coefficients in the surface
response have a minus sign. The stronger single-site condition
implies it by counting at most $4(j+1)n^3$ sites across the two
interfaces. Inserting the bounds gives
$F_c(S)\le 64uL_i^3 C a^\epsilon$, which tends to zero at fixed
$i,\ell$. The power gain beyond $a^3$ matters. An area count by
itself supplies no bound on an individual response.

The logarithmic heat accuracy works on a tail of slopes. It can
meet the unbounded set for **this direction** without intersecting
two arbitrary unbounded sets. The proof does not choose a single
slope for all directions.

## Return to the requested plane

The [sharp comparison](SharpForm.lean) uses the vacuum factor from
[normalization](normalization.md). [Finite differences](Differences.lean)
applied to the whole shifted product, together with
[one-step parity](HalfStep.lean), return the form to the coordinate
plane. For each prescribed integer $q$ the [entrywise error](PlaneMatrix.lean)
is at most $a^q$ eventually for this fixed family. For a target
$\eta>0$ the [final allocation](Coordinate.lean) uses
$\min(1,\eta/(2\,\mathrm{price}(c)+2))$.
The resulting statement is that the complex quadratic lies within
$\eta$ of some nonnegative real, eventually in the cutoff.
It makes no exact finite-cutoff positivity assertion for the sharp
overlap matrix.
