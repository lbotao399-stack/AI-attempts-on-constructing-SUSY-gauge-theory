# A two-step coarse-alignment obstruction and an explicit admitted neighborhood

26 November 2026, UTC. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/terminal_normalization`. Continuation of Issue 148,
Cliff40-14, Wilson–Majorana route, after PR167 at
`9ce8a0d8426c15488b61b60059a7ffa06b4021a0`.

## 1. Result, physical history, and earlier work

On the valid finite geometry

\[
                         144\longrightarrow48\longrightarrow16,
\tag{1}
\]

the two successive physical centered ratio-three kernels admit the
following exact statements, with every site, four-spinor, three adjoint
colors, thermal sign, source coefficient, and scalar normalization retained.

* For **every** original bare mass \(-1/2592\le m<0\), there are flat
  original and intermediate gauge connections, with the same thermal
  holonomy, for which the second lifted fermion matrix has at least eight
  zero modes. At \(m=0\) there is an explicit zero without using a physical
  inverse. Both connections occur in the support of the actual positive
  October gauge kernel. Their plaquettes are all the identity.
* In a neighborhood of any coherent flat pair, if both oriented adjoint
  link errors are at most \(1/2232\), the complete two-step joint fermion
  matrix and its successive lifted Schur matrices have Hermitian part at
  least \(1/72\), throughout \(|m|\le1/2592\). This is an open,
  nonempty physical domain, and supplies the full covariance, original
  source, and Pfaffian data below. Its complement is still integrated.

The first statement rules out a uniform positive lifted gap on the entire
compact **independent** intermediate-link domain. It does not make the
physical integral singular. The second statement does not estimate the
conditional mass of its complement or the generated connected activities.

The actual notation and normalization come from [N15], the complete
source identity [Block], and the matrix-contact composition in [PR157].
Here \(U\) is the original gauge connection, \(V\) the intermediate
connection, and \(V_2\) the final connection. The successive centered
all-shortest-path averages are \(Q_1(U)\) and \(Q_2(V)\). Their norms
are at most one. Their adjoints equal their real transposes. They act
trivially on the complete spinor. In general \(Q_jQ_j^\dagger\ne I\);
the equalities used below are proved only for the displayed flat fields.

Write \(V_0,V_1,V_2\) in a volume exponent for the numbers of sites at
these three levels; an argument \(V_2\) of a gauge kernel still denotes
the final connection. The Majorana fields are respectively \(\lambda\),
\(\chi_1\), and \(\chi_2\), with their original charge matrices and
oriented measures. The physical fermion kernels are

\[
K_j=3^{-6V_j}
\exp\left[-\frac32
 (\chi_j-Q_j\chi_{j-1}/\sqrt3)^TC_j
 (\chi_j-Q_j\chi_{j-1}/\sqrt3)\right],\quad \chi_0=\lambda.
\tag{2}
\]

Each has oriented coarse integral one. The original bare matrix is
\(D_W(m;U)\), with its unchanged Wilson parameter one. At fixed
\((U,V)\), integrating \(\lambda\) first uses

\[
\begin{split}
L_1&=D_W(m;U)+Q_1^\dagger Q_1,\\
D_1&=3I-3Q_1L_1^{-1}Q_1^\dagger,\\
L_2&=D_1+Q_2^\dagger Q_2.
\end{split}
\tag{3}
\]

These are the full pointwise fermion matrices before gauge averaging.
They are not the quadratic coefficient of an averaged interacting
logarithm. The latter retains all its generated degrees.

The complete joint matrix in the variables \((\lambda,\chi_1)\) is

\[
\mathcal L=
\begin{pmatrix}
 L_1&-\sqrt3Q_1^\dagger\\
 -\sqrt3Q_1&3I+Q_2^\dagger Q_2
\end{pmatrix}.
\tag{4}
\]

The multiplication of (2) determines (4), including both cross terms.
In particular, its Schur matrix after eliminating the original fine
variables is exactly \(L_2\). On the mass cap, [N15] already proves
\(\operatorname{Re}L_1\ge1/54+m\ge47/2592\), for every compact
\(U\). No inverse of an original massless physical matrix is assumed.

Earlier results are used with their stated scopes. The [PR166 free chart]
enlarges the complete free mass disk to \(1/64\), and [PR166] proves the bare same-law
recentering bound \(\operatorname{Re}D_1\ge3m/(1+m)\). Those results
are not new here. [PR157], sections 1–2, requires every later coarse edge
to be an ordered product in the **same original fine field**. Its composed
gap remains valid on that declared domain. [PR156] already gives general
complete-operator perturbation tests and conditional history recursions.
The new negative result concerns independent intermediate links allowed
by the actual soft gauge kernel. The positive result derives a concrete
two-step baseline and radius covering the whole stated signed mass cap.

## 2. Two flat connections in the actual domain

Take periodic spatial directions and the original antiperiodic temporal
seam. All original fundamental links are the identity except the temporal
links crossing that seam, which equal \(i\sigma_3\). All plaquettes are
the identity. On the two-dimensional adjoint color plane rotated by
\(\sigma_3\), its adjoint holonomy is minus the identity. The thermal
seam sign therefore makes every covariant temporal shift act as the
identity on a constant section in this plane. The third color retains
the original antiperiodic shift. All four spinors are present in each
color. This is the same allowed thermal-holonomy example used in [PR157],
section 2; it changes no boundary condition of the model.

Let the coherent intermediate flat connection be the ordered products
of the original links. Modify it by a periodic gauge transformation on
the intermediate lattice. Within each centered three-cell, use the first
two spatial coordinates. Its fundamental phase is
\(\exp(i\theta\sigma_3/2)\) at the four axis sites,
\(\exp(-i\theta\sigma_3/2)\) at the four corner sites, and the identity
at the center. It is constant in the remaining two coordinates and is
repeated with period three. Transform the intermediate links by the usual
endpoint gauge rule. This defines \(V\); the original \(U\) is fixed.

The transformation is periodic and commutes with the temporal holonomy.
Thus \(V\) is flat with that same holonomy, and every shortest path
between two sites has the same transport. Consequently
\(Q_1Q_1^\dagger=I\) and \(Q_2Q_2^\dagger=I\) on these flat
fields. The product \(Q_2(V)Q_1(U)\) is generally not the average using
paths in \(U\). The relative endpoint frames cannot be changed in one
level while holding the other physical field fixed.

For either charged conjugate color, the normalized second-cell Fourier
amplitudes, up to conjugation, are exactly

\[
\begin{array}{c|c|c}
\text{two-dimensional alias}&\text{amplitude}&\text{multiplicity}\\ \hline
(0,0)&(1+8\cos\theta)/9&1\\
\text{one nonzero coordinate}&(1-\cos\theta+3i\sin\theta)/9&4\\
\text{two nonzero coordinates}&(1-\cos\theta-3i\sin\theta)/9&4.
\end{array}
\tag{5}
\]

The nonzero coordinates label \(\pm2\pi/3\). The other 72 members
of the complete four-dimensional second-step alias list have exactly
zero amplitude because the phase is constant in the other coordinates.
They are zero terms of the exact sum, not omitted physical modes.

The zero-alias squared amplitude and each of the other eight squared
amplitudes are

\[
w_0=\frac{(1+8\cos\theta)^2}{81},\qquad
w_{\ne0}=\frac{10-2\cos\theta-8\cos^2\theta}{81}
        =\frac{1-w_0}{8}.
\tag{6}
\]

Their sum is one at every \(\theta\). Thus second-map coisometry does
not bound the overlap with the fine constant section: at
\(\cos\theta=-1/8\), that overlap is exactly zero. In particular

\[
 (T_\mu(U)-I)\psi=0\quad\text{for every }\mu,
 \qquad Q_2(V)Q_1(U)\psi=0,
 \qquad \psi\ne0,
\tag{7}
\]

for each constant section in the full two-color/four-spinor space.
No finite constant can therefore give the proposed all-compact inequality
\(\|\psi\|^2\le A\|Q_2Q_1\psi\|^2+
B\sum_\mu\|(T_\mu(U)-I)\psi\|^2\), for any finite \(A,B\).
This statement is independent of an estimate's numerical sharpness.

## 3. The full first-step aliases and a compact negative-mass witness

For \(-1/2592\le m<0\), the physical fine matrix on this flat field
is invertible. Its only possible real free zeros would require all sine
terms to vanish and a mass in \(\{0,-2,-4,-6,-8\}\). The full first
blocked matrix is invertible by the Pfaffian/determinant identity in
[N15]. Its inverse on either charged color is the complete expression

\[
D_1(p)^{-1}=\frac13I+
\frac13\sum_{\ell\in\{-1,0,1\}^4}w_3(p,\ell)
\left[D_W\left(\frac{p+2\pi\ell}{3};0\right)+m\right]^{-1}.
\tag{8}
\]

Here \(w_3\) is the squared centered box multiplier already defined in
[N15], and the sum has all 81 aliases. For real momenta these weights
are nonnegative and sum to one. The contact \(I/3\) is retained.
At \(p=0\), the exact scalar value is

\[
r_0=\frac{1+m}{3m},\qquad D_1(0)^{-1}=r_0I.
\tag{9}
\]

At the eight nonzero second aliases in (5), denote the scalar Clifford
coefficient of (8) by \(r(p)\), and its average over those eight points
by \(\bar r\). Explicitly, with the fine momentum in the summand of
(8), its scalar contribution is

\[
r(p)=\frac13+\frac13\sum_{\ell}w_3(p,\ell)
\frac{m+\sum_\mu(1-\cos((p_\mu+2\pi\ell_\mu)/3))}
{\left[m+\sum_\mu(1-\cos((p_\mu+2\pi\ell_\mu)/3))\right]^2
 +\sum_\mu\sin^2((p_\mu+2\pi\ell_\mu)/3)}.
\tag{10}
\]

Every one of the corresponding fine aliases has a component of absolute
value at least \(2\pi/9\), after choosing the centered representative.
The elementary chord inequality \(\sin x\ge2x/\pi\) for
\(0\le x\le\pi/2\) gives

\[
\begin{split}
m+\sum_\mu(1-\cos((p_\mu+2\pi\ell_\mu)/3))
&\ge\frac8{81}-\frac1{2592}=\frac{85}{864},\\
\frac13\le r(p),\bar r&\le\frac13+\frac{288}{85}
                         =\frac{949}{255}.
\end{split}
\tag{11}
\]

The full non-scalar Clifford coefficient of (8) is odd under
\(p\mapsto-p\). This follows by relabeling the whole alias set
\(\ell\mapsto-\ell\): its scalar numerator, denominator, and weights
are even; each sine numerator is odd. Since all eight weights (6) agree,
every one of the four Clifford-odd coefficients cancels in their sum.
No spinor eigenspace or scalar substitute for the Dirac operator is used.

On the final constant thermal sections in this color plane, the exact
determinant-lemma matrix is consequently

\[
I+Q_2D_1^{-1}Q_2^\dagger
=\left[1+w_0r_0+(1-w_0)\bar r\right]I.
\tag{12}
\]

Define the compact gauge parameter by

\[
w_0=\frac{1+\bar r}{\bar r-r_0},\qquad
\cos\theta=\frac{9\sqrt{w_0}-1}{8},\qquad0<\theta<\pi.
\tag{13}
\]

These specify an actual real compact connection. Indeed (9)–(11) give

\[
0<-4m\le w_0\le\frac{301}{55296}<1,
\qquad -\frac18<\cos\theta<1.
\tag{14}
\]

For the upper bound, \(r_0\le-2591/3\), and the displayed ratio
increases with \(\bar r\) and \(r_0\); substitute
\(\bar r=949/255\), \(r_0=-2591/3\). For the lower bound substitute
\(\bar r=1/3\) at the fixed mass. Equation (13) now makes (12)
exactly zero. For any nonzero constant final spinor \(v\) in these two
colors, \(D_1^{-1}Q_2^\dagger v\ne0\), and

\[
L_2D_1^{-1}Q_2^\dagger v
=Q_2^\dagger[I+Q_2D_1^{-1}Q_2^\dagger]v=0.
\tag{15}
\]

The eight independent choices of \(v\) give eight independent zero
modes of the **full** second lifted matrix. The third color is still
present and integrated. A null vector of (4) is obtained by adjoining
\(\sqrt3L_1^{-1}Q_1^\dagger D_1^{-1}Q_2^\dagger v\) in its fine
slot. Hence the complete joint lifted Pfaffian also vanishes.

At \(m=0\), (7) directly gives a zero of \(L_2\): the first physical
block maps the fine parallel section to a coarse parallel section with
\(D_1\chi_1=0\), and \(Q_2\chi_1=0\). Only the uniformly gapped
\(L_1^{-1}\) is used. Equations (8)–(13) are not used at this endpoint.

The literal composition also displays the obstruction. On these flat
fields its contact is \(4I/9\), its mean is \(Q_2Q_1\lambda/3\),
and its collapsed fine matrix is

\[
D_W(m;U)+\frac14(Q_2Q_1)^\dagger(Q_2Q_1).
\tag{16}
\]

For nonzero \(m\), (12) equals \(4/3\) times the determinant-lemma
matrix for (16). This follows from (8) and \(Q_2Q_2^\dagger=I\).
Using the direct ratio-nine contact \(I/9\) would change the penalty
coefficient from \(1/4\) to one and would be a different retained-source
map. At the same witness its determinant-lemma matrix is \(-3I\), not
zero. At \(m=0\), (7) annihilates (16) directly.

## 4. Actual kernel support and the full source polynomial at the zero

The gauge connection at the intermediate level is integrated under the
original normalized gauge kernel; it is not constrained to be an ordered
product of the fine links. Under the source's original branch hypothesis,
[Kernel], equation (3), proves at every finite nonnegative coupling

\[
K^{{\rm g}}_\beta(U,V)
\ge \exp[-8\beta\,\mathrm{penalty}\,V_1]>0.
\tag{17}
\]

Every likelihood tag, prediction, Haar denominator, and bond is included
in this inequality. It applies to our flat pairs, and to neighborhoods
of them; neither a plaquette restriction nor a holonomy restriction
removes this witness from the actual kernel's support. The original
Wilson gauge action of both displayed connections is zero. The kernel
penalty for their relative alignment is still present. It need not be
small at weak coupling.

For the actual bare first step, the lifted body
\(f_m(U)=3^{-6V_1}\operatorname{Pf}(C_0L_1)/\operatorname{Pf}(C_0)\)
is positive on the entire compact cycle by the inherited first gap and
the charge-compatible accretive homotopy. Thus the actual normalized law

\[
\nu_{m,V}(dU)=
\frac{K_1^{\rm g}(U,V)e^{-S_{\rm g}(U)}f_m(U)}
 {\int K_1^{\rm g}(U,V)e^{-S_{\rm g}(U)}f_m(U)\,dU}\,dU
\tag{17a}
\]

also has full compact support. Its denominator is finite and strictly
positive. Reweighting by this **actual** lifted body therefore does not
remove the obstruction. This statement concerns the original bare input;
it is not a positivity assertion for an arbitrary additional interaction.

The full two-step physical density is still obtained by integrating

\[
K_1^{\rm g}(U,V)K_2^{\rm g}(V,V_2)e^{-S_{\rm g}(U)}
\int d_{C_0}\lambda\,d_{C_1}\chi_1\,
 K_2K_1
 e^{-\lambda^TC_0D_W(m;U)\lambda/2+\eta^TF\lambda-W}
\tag{18}
\]

over **all** original and intermediate compact links. Here \(F\) is
the entire original source-row matrix, the odd \(\eta\) are placed
on the left, and \(W\) may contain every additional original field and
source coefficient. No term of (18) is discarded. At finite volume the
Berezin integrals are finite coefficient extractions. Their original
compact gauge integrals remain finite.

For clarity, when \(W=0\), write the combined field as
\(z=(\lambda,\chi_1)\), its charge form as
\(C_{01}=C_0\oplus C_1\), and the complete original-source matrix as
\(\widetilde F=(F,0)\). Write \(B=(0,Q_2)\), a row on that same
full space. On an invertible joint domain, exact completion gives

\[
\begin{split}
&3^{-6(V_1+V_2)}\frac{\operatorname{Pf}(C_{01}\mathcal L)}
 {\operatorname{Pf}(C_{01})}\,
\exp\left[-\frac12\chi_2^TC_2
 (3I-3B\mathcal L^{-1}B^\dagger)\chi_2\right.\\
&\hspace{23mm}\left.
 +\sqrt3\eta^T\widetilde F\mathcal L^{-1}B^\dagger\chi_2
 -\frac12\eta^T\widetilde F\mathcal L^{-1}
 C_{01}^{-1}\widetilde F^T\eta\right].
\end{split}
\tag{19}
\]

Both extensive kernel scalars, the oriented Pfaffian, the original-source
contact and the complete mixed row remain. With \(W\), multiply (19)
by its full normalized joint Gaussian integral after the exact shift

\[
z\longmapsto z+\sqrt3\mathcal L^{-1}B^\dagger\chi_2
                 -\mathcal L^{-1}C_{01}^{-1}\widetilde F^T\eta.
\tag{20}
\]

All of the shifted exponential is retained. Formula (19) with an inverse
is used only where that inverse exists. At the constructed zeros,
(18) itself is the definition. Expanding its finite exterior exponential
expresses every coefficient as a signed Pfaffian minor of
\(C_{01}\mathcal L\), followed by the same complete linear source
substitution. Thus every coefficient in (19) has this inverse-free
polynomial continuation. A vanishing scalar Pfaffian is not a vanishing
full polynomial. For example, in the universal canonical source
polynomial \(F=I\), saturating all original fine source generators first
leaves the intermediate Gaussian with matrix
\(3I+Q_2^\dagger Q_2\), whose Pfaffian is nonzero. The prescribed
complete row family is its unchanged substitution; an arbitrary row
matrix need not span that example coefficient. The exact finite fixture
in the verifier checks all 4096 canonical source labels at a lifted zero.

This obstruction therefore concerns an attempted positive, uniformly
invertible pointwise supplier for the two-step history. It is not a
claim that a fully gauge-averaged denominator vanishes or that the
original physical source functional is ill-defined. Near the zero,
uniform inverse bounds still fail; the Pfaffian-minor representation
must be retained when paying that part of the actual gauge integral.

## 5. A coherent flat baseline with a signed-mass gap

We next supply a useful domain rather than only a negative result.
Fix any flat original connection, and let the intermediate comparison
connection be its exact ordered blocked transports in the **same frames**.
Its holonomies need not be trivial. Within each centered nine-cell the
composition equals the complete covariant box average \(Q_9\). Both
successive maps are coisometries at this baseline. The composed contact
is \(4I/9\), exactly as in [PR157].

Here is an elementary sharper flat-cell inequality. On a one-dimensional
nine-site line, the exact pairwise variance identity and path telescoping
give, for each Hilbert-valued field,

\[
\begin{split}
\sum_{i=0}^{8}\|\psi_i-\overline\psi\|^2
&=\frac19\sum_{i<j}\|\psi_i-\psi_j\|^2\\
&\le\sum_{k=1}^{8}\frac{k(9-k)}2\|\psi_k-\psi_{k-1}\|^2
\le10\sum_{k=1}^{8}\|\psi_k-\psi_{k-1}\|^2.
\end{split}
\tag{21}
\]

The coefficient follows exactly from
\(\sum_{i<k\le j}(j-i)=9k(9-k)/2\). Iterating the four ordinary
coordinate averages, or applying the pairwise variance inequality
successively while averaging the other coordinates, gives the same
constant ten multiplying the sum of the four directional edge energies.
Unitary parallel transport trivializes a flat connection inside each
cell; its seam signs are included. Therefore

\[
\|\psi\|^2-\|Q_9\psi\|^2
\le10\sum_{\mu=0}^{3}\|(T_\mu-I)\psi\|^2.
\tag{22}
\]

Every field remains in this quadratic-form estimate. Adding the exact
composed penalty in (16) yields

\[
\operatorname{Re}\left[D_W(m)+\frac14Q_9^\dagger Q_9\right]
\ge\left(\frac1{20}+m\right)I
\ge\frac{643}{12960}I,
\qquad |m|\le\frac1{2592}.
\tag{23}
\]

This is stronger at two fixed steps than the conservative general-
calendar estimate in [PR157], and uses flat coherence explicitly.
The entire quadratic compensation is included: the coefficient is
\(1/4\), not the direct-block coefficient one.

Set \(B_1=3I+Q_2^\dagger Q_2\) just for this square calculation.
At the flat baseline, the exact inverse identity is

\[
B_1^{-1}=\frac13I-\frac1{12}Q_2^\dagger Q_2,
\quad B_1\ge3I,
\quad \|\sqrt3B_1^{-1}Q_1\|\le\frac1{\sqrt3}.
\tag{24}
\]

Completing the joint quadratic form (4) by eliminating its second slot
leaves exactly (16). For arbitrary full test spinors \(x,y\),

\[
\begin{split}
\operatorname{Re}\langle(x,y),\mathcal L(x,y)\rangle
&\ge\frac{643}{12960}\|x\|^2
  +3\|y-\sqrt3B_1^{-1}Q_1x\|^2,\\
\|x\|^2+\|y\|^2
&\le\frac53\|x\|^2
  +2\|y-\sqrt3B_1^{-1}Q_1x\|^2.
\end{split}
\tag{25}
\]

Thus the complete joint matrix satisfies

\[
\operatorname{Re}\mathcal L\ge\frac{643}{21600}I
                              >\frac1{36}I.
\tag{26}
\]

This argument uses the full joint matrix rather than a scalar mass
recursion or a free zero-momentum test.

## 6. Actual compact neighborhoods and complete source bounds

Let \(\epsilon_f\) and \(\epsilon_c\) be the suprema of the oriented
adjoint-link differences from the coherent flat baseline, respectively
on the original and intermediate lattices, in the same frames. Real
compact gauge fields are meant here. The intermediate field may vary
independently; it need not remain an exact product. Each centered
ratio-three path has at most four edges, and the original normalized
path weights and disjoint cells give

\[
\|\Delta D_W\|\le8\epsilon_f,\quad
\|\Delta Q_1\|\le4\epsilon_f,\quad
\|\Delta Q_2\|\le4\epsilon_c,\quad
\|\Delta(Q_j^\dagger Q_j)\|\le2\|\Delta Q_j\|.
\tag{27}
\]

The last inequality uses the contraction property of both actual
compact maps; there is no omitted quadratic error. These path estimates
are the ones already proved in [PR156], equation (18). Applied to the
**complete joint** matrix (4), they give the concrete new two-step price

\[
\|\Delta\mathcal L\|
\le(16+4\sqrt3)\epsilon_f+8\epsilon_c
<23\epsilon_f+8\epsilon_c.
\tag{28}
\]

In particular,

\[
\boxed{\quad
\epsilon_f,\epsilon_c\le\frac1{2232}
\quad\Longrightarrow\quad
\operatorname{Re}\mathcal L\ge\frac1{72}I,
\qquad\|\mathcal L^{-1}\|,\|\mathcal L^{-\dagger}\|\le72.
\quad}
\tag{29}
\]

Indeed \(31/2232=1/72\), and (26) has a strict additional margin.
The strict inequalities define a nonempty open set of full compact
link configurations. It contains configurations with nonidentity
plaquettes. It is a domain on which the original integrand can be
estimated, not a restriction of the gauge integration.

Principal blocks inherit the joint lower bound. A Schur matrix inherits
it by evaluating the joint form on the vector whose eliminated block
has zero first component after applying the joint matrix. Consequently

\[
\operatorname{Re}L_1\ge\frac1{72}I,\qquad
\operatorname{Re}L_2\ge\frac1{72}I,\qquad
\|L_1^{-1}\|,\|L_2^{-1}\|\le72.
\tag{30}
\]

The analogous elimination of the second slot also inherits this bound;
away from the flat baseline its exact collapsed contact is the full
matrix \(I/3+Q_2Q_2^\dagger/9\), not silently \(4I/9\).

Charge skewness and the original quaternionic reality hold for (4).
The line from the identity to \(\mathcal L\) stays accretive in (29),
so its normalized Pfaffian is real, never zero, and positive at its
identity endpoint. This proves the sign in (19). Determinant positivity
alone is not used to fix that sign. The exact pointwise scalar lower
bound in this domain is

\[
3^{-6(V_1+V_2)}
\frac{\operatorname{Pf}(C_{01}\mathcal L)}{\operatorname{Pf}(C_{01})}
\ge3^{-6(V_1+V_2)}72^{-6(V_0+V_1)}.
\tag{31}
\]

It is extensive and is not claimed as a bound on the full signed
conditional gauge denominator.

The same inverse controls the complete original-source data in (19):

\[
\begin{split}
\|\mathcal L^{-1}C_{01}^{-1}\|&\le72,\\
\|\sqrt3\mathcal L^{-1}B^\dagger\|&\le72\sqrt3,\\
\|\sqrt3\widetilde F\mathcal L^{-1}B^\dagger\|
 &\le72\sqrt3\|F\|,\\
\|\tfrac12\widetilde F\mathcal L^{-1}C_{01}^{-1}\widetilde F^T\|
 &\le36\|F\|^2.
\end{split}
\tag{32}
\]

The contact matrix norm is its complex operator norm; the transpose has
the same norm. The unchanged exterior Gaussian estimate applies to the
full polynomial after (20), with covariance radius \(\sqrt{72}\) and
the displayed full mean/source shift. No assertion that its accumulated
interaction satisfies a rooted smallness condition is made. The full
Gaussian factors in (19) are retained exactly, as required by the
source-completion correction already documented in [PR156].

## 7. Mass chart, complete compensation, and the remaining admission gap

The original bare mass in (3) is used at every step of this proof.
For a flat coherent first block, its cover-symbol mass is
\(3m/(1+m)\), and [PR166] already proves that this lies in its complete
free disk throughout the cap. It remains a different coordinate from
the physical bare Ward mass on a newly introduced 48-site regulator.
No equality between those Ward functionals is inferred here.

The earlier period-48 reference root lies inside the negative mass cap,
but the original 48-site lattice itself supports only one ratio-three
step, \(48\to16\). Geometry (1) is used for the two-step obstruction
and neighborhood. All three periods are divisible by four. These facts
do not establish Calendar.Fits, the patch conditions, or a running
physical Ward-root trajectory.

An exact change of reference moves the entire quadratic difference into
the interaction with the opposite sign. Multiplying the complete
exponentials then restores precisely (18), including its scalar,
original-source rows, contacts, and all mass derivatives. The bare
recentering identity of [PR166] explicitly leaves the fine matrix
unchanged. Applied successively with its whole compensation retained,
it cannot remove the actual lifted zero of (4). A different auxiliary
gapped reference remains possible, but the full compensating interaction
and its normalized source functional must then be estimated. Its
smallness is not supplied by a relabeling of the scalar mass.

The new supplier is (29)–(32), for a concrete open two-step physical
domain at the original signed mass cap. The precise obstruction is
(7), (12)–(17), to extending such a gap to all independent compact
intermediate connections. The remaining task is to pay the complement
under the actual two-kernel, Pfaffian-weighted gauge law, using the full
inverse-free source polynomial where necessary, and to establish the
complete generated coefficient/response/activity bounds. No field,
holonomy sector, source coefficient, or interaction degree is removed.
No milestone, status, route score, or full criterion is changed.

## 8. Reproduction and attribution

`verify_coarse_alignment.py` is a self-contained exact rational and
cyclotomic calculation. Its certificate distinguishes mathematical
proof, actual finite Fourier identities, and the separate twelve-coordinate
source-polynomial fixture. It checks the full alias weights and Clifford
coefficients, all 4096 fixture source labels, kernel-contact controls,
thermal signs, the nine-cell variance coefficients, and the stated
positive-domain constants. The volume-uniform inequalities are proved
above; they do not follow merely from the finite checks.

All imported source revisions and Git blobs are recorded in
`source_registry.json`. A separate internal AI review is requested from
`/root/cliff_task_audit`. That reviewer did not author this proof. This
is not an external human or different-model-family referee report.

[N15]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/15_majorana_block.md
[Block]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/exact_blocking.md
[Kernel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/october_route_20261125/w5_soul_step/review/october_kernel_positivity.md
[PR156]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0e175ed47901ee45e0e6d9fbf9d54a6476915191/n1/research/cliff40_20261126/03/admitted_curved_history.md
[PR157]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md
[PR166]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fe36a1e907970591eebf7bf74ef593c8575279b0/n1/research/cliff40_20261126/15/joint_domain/complete_mass_recentering.md
[PR166 free chart]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fe36a1e907970591eebf7bf74ef593c8575279b0/n1/research/cliff40_20261126/15/joint_domain/enlarged_free_mass_chart.md
