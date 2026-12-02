# Conditional Wilson block tails for the complete absolute cofactor

Human operator: Li Botao. Derivation: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root` and `/root/rg_supplier`. The block Hessian and tensor Legendre
arguments were obtained in parallel; `/root` sharpened the displayed
constant. Independent review is required before using this note as a
supplier. This note changes no scoring file.

The theorem concerns the original compact fundamental-link integral
on the admitted periods $3\mid N$, $N\ge36$.
The polynomial can be the original oriented Majorana Pfaffian, a complete
undivided source cofactor, or a full finite array of such cofactors with
a fixed norm. All other original links are conditioned at arbitrary
values. There is no good-boundary assumption, auxiliary mass insertion,
or division by a fixed-field Pfaffian.

The normalization in the theorem is the integral of the **absolute
cofactor norm**. Its relation to the original signed partition or to a
particular positive integrated current is a separate obligation.

## 1. Exact theorem

Choose any nonempty set of $L$ original links on the four-dimensional
periodic lattice. Let $E$ be the sum of $1-q_P$ over all elementary
plaquettes that contain at least one chosen link, where $q_P$ is the
fundamental half-trace. The plaquettes with no chosen link are fixed and
cancel from this conditional normalization. Write $E_{\min}$ for the
minimum of this $E$ over the chosen compact links, at the prescribed
exterior.

Let $p$ be a polynomial in these links, of quaternion degree at most
$d$ separately in each link, where $d$ is a nonnegative integer.
The coefficients may depend arbitrarily
on the conditioned exterior. It may take values in any finite normed
vector space; write $\|p\|$ for that norm. Scalar absolute value is
included. The norm must be fixed while the selected links vary.
A binomial coefficient with upper entry below six is understood to be
zero in each explicit finite sum below.
For every $\beta\ge0$ and every $a\ge0$, the exact conditional
absolute-cofactor probability obeys

\[
 \boxed{
 \frac{\displaystyle\int_{E\ge E_{\min}+a}
            \|p\|e^{-\beta E}\,dU}
      {\displaystyle\int\|p\|e^{-\beta E}\,dU}
 \le
 \min\!\left\{1,
       \left[1800\,588^d(1+\beta)^{d+3/2}\sum_{k=0}^{3}\binom3k\binom{2d-k+6}{6}\right]^L e^{-\beta a}\right\}.
 }
 \tag{1}
\]

The integrals include every selected link with probability Haar measure.
If $p$ vanishes identically on this exterior, use the undivided form of
(1): both integrals are zero. Thus no zero-valued conditional denominator
has to be assigned a probability.

The explicit normalizer estimate behind (1) is

\[
 \boxed{
 \int\|p\|e^{-\beta(E-E_{\min})}\,dU
 \ge
 \sup_U\|p(U)\|\left[1800\,588^d(1+\beta)^{d+3/2}\sum_{k=0}^{3}\binom3k\binom{2d-k+6}{6}\right]^{-L}.
 }
 \tag{2}
\]

These bounds allow arbitrary coupling between the chosen links through
the original Wilson plaquettes and through the entire cofactor.

## 2. The original Wilson action near its conditional minimum

A minimum exists because the product of the selected copies of $SU(2)$
is compact. Center a stereographic chart at a minimizing configuration
by a fixed left or right Haar translation on each selected link. These
translations preserve its polynomial degree.

For the three real stereographic coordinates of a link, write

\[
 U(x)=\left(\frac{1-|x|^2}{1+|x|^2},
              \frac{2x}{1+|x|^2}\right),
 \qquad
 dU=\frac4{\pi^2}(1+|x|^2)^{-3}\,d^3x.
 \tag{3}
\]

The quaternion geodesic from the chart center to $U(x)$ has length
\(2\arctan|x|\le2|x|\). Keep these lengths fixed and travel along all
the selected geodesics with a common parameter between zero and one.
For each fundamental plaquette, the absolute second derivative of its
half-trace is at most the square of the sum of the lengths of its
moving factors. Cauchy--Schwarz bounds this by four times the sum of
their squared lengths. A link belongs to six plaquettes. Consequently

\[
 |E''|\le24\sum_{e\;\mathrm{selected}}(2\arctan|x_e|)^2.
\]

The first derivative is zero at the minimizing configuration. Twice
integrating the second-derivative upper bound gives

\[
 0\le E-E_{\min}
 \le12\sum_{e\;\mathrm{selected}}(2\arctan|x_e|)^2
 \le48\sum_{e\;\mathrm{selected}}|x_e|^2.
 \tag{4}
\]

This estimate uses fundamental quaternion length. There is no adjoint
angle factor missing from (4).

Choose

\[
 r^2=\frac1{144(1+\beta)}
\]

and restrict all three stereographic coordinates of each selected link
to $[-r,r]$ in this lower integral only. Then

\[
 |x_e|^2\le3r^2\le\frac1{48},\qquad
 \beta(E-E_{\min})\le144\beta Lr^2\le L,
\]

and the Haar density in (3) is at least

\[
 \frac4{\pi^2}\left(\frac{48}{49}\right)^3.
 \tag{5}
\]

No configuration has been removed from the theorem. The small cube is
used only to obtain a lower bound on its full normalizing integral.

## 3. Complete tensor Legendre reconstruction

For one selected link, multiply the substituted polynomial by
$(1+|x|^2)^d$. The result is a polynomial of total degree at most
$2d$ in its three stereographic coordinates. This holds for each
selected link independently. Use the ordinary Legendre polynomials on
$[-1,1]$, with the probability measure $du/2$, to reconstruct these
polynomials on the rescaled cube $x=ru$.

The squared-norm weights of the tensor Legendre basis sum to

\[
 \sum_{\alpha_1+\alpha_2+\alpha_3\le2d}
       \prod_{j=1}^{3}(2\alpha_j+1)
 =\left(\sum_{k=0}^{3}\binom3k\binom{2d-k+6}{6}\right).
 \tag{6}
\]

Indeed the generating series for the left-hand side is
$(1+z)^3/(1-z)^7$, whose coefficient at $z^{2d}$ is precisely the
finite integer sum in §1. Each Legendre polynomial has magnitude at
most one on $[-1,1]$. For a real argument outside that interval its
integral representation gives magnitude at most
$(2\max(1,|u|))^n$ in degree $n$. Thus, after division by
$(1+|x|^2)^d$, the reconstruction kernel has norm at most

\[
 4^d r^{-2d} \left(\sum_{k=0}^{3}\binom3k\binom{2d-k+6}{6}\right).
\]

The multiplier at a reconstruction node contributes at most
$(1+3r^2)^d\le(49/48)^d$. Applying the triangle inequality inside the
Legendre integral therefore gives, for all the links at once,

\[
 \sup_U\|p(U)\|\le
 \left[
   \frac{4^d(49/48)^d \left(\sum_{k=0}^{3}\binom3k\binom{2d-k+6}{6}\right)}{8r^{2d+3}}
 \right]^L
 \int_{[-r,r]^{3L}}\|p(U(x))\|\,d^{3L}x.
 \tag{7}
\]

This remains valid for a vector or tensor polynomial with any fixed
norm: the scalar reproducing kernel is unchanged, and the triangle
inequality introduces no factor equal to the dimension of its values.
The missing antipodal point of each stereographic chart follows by
continuity. Hence the supremum in (7) is on the whole compact product,
including the points outside the chart cube.

Combining (4), (5) and (7) gives

\[
 \int\|p\|e^{-\beta(E-E_{\min})}\,dU
 \ge
 \sup_U\|p(U)\|\left[
    54e\pi^2\left(\frac{49}{48}\right)^3
       \left(\sum_{k=0}^{3}\binom3k\binom{2d-k+6}{6}\right)\,588^d(1+\beta)^{d+3/2}
   \right]^{-L}.
 \tag{8}
\]

For the constant, $12^3/32=54$ and
$12^2\cdot4\cdot49/48=588$. The elementary strict inequalities

\[
 e<3,\qquad \pi^2<10,\qquad
 \left(\frac{49}{48}\right)^3<\frac{10}{9}
\]

show that the leading factor in (8) is less than (1800). This proves
(2). On the event in (1), the unnormalized integral after removing
$e^{-\beta E_{\min}}$ is at most $(\sup_U\|p(U)\|)e^{-\beta a}$, since product
Haar has total mass one. Division by (2) proves (1).

## 4. A flat competitor pays arbitrary boundary values explicitly

Take an open coordinate cube with $\ell^4$ vertices,
$2\le\ell\le N-2$, and vary all links whose two endpoints lie in it.
There are exactly

\[
 L=4(\ell-1)\ell^3
\]

such links. The numbers of fully internal and mixed boundary plaquettes
are, respectively,

\[
 6(\ell-1)^2\ell^2,
 \qquad 24(\ell-1)\ell^2.
 \tag{9}
\]

For each of the six coordinate planes, a mixed plaquette crosses one of
the two boundary faces perpendicular to one of its two axes. The
remaining axis has $\ell-1$ positions and the other two coordinates
have $\ell^2$ positions. This counts $4(\ell-1)\ell^2$ mixed
plaquettes per plane, with no duplication.

Set every varied link to the identity, leaving all exterior links at
their arbitrary prescribed values. Every internal plaquette then has
zero action. Each mixed plaquette has action between zero and two.
Therefore

\[
 E_{\min}\le48(\ell-1)\ell^2.
 \tag{10}
\]

Since the mixed plaquette actions are nonnegative, (1) implies the
conditional bound

\[
 \boxed{
 \Pr_{\|p\|}\!\left(
    E_{\mathrm{internal}}\ge48(\ell-1)\ell^2+a
       \,\middle|\,\mathrm{exterior}\right)
 \le
 \min\!\left\{1,
   \left[1800\,588^d(1+\beta)^{d+3/2}\sum_{k=0}^{3}\binom3k\binom{2d-k+6}{6}\right]^{4(\ell-1)\ell^3}
   e^{-\beta a}\right\}.
 }
 \tag{11}
\]

Thus rough exterior configurations are paid by the displayed boundary
term, rather than being excluded or assumed typical.

For disjoint collections of internal links, apply (11) successively to
events involving only the internal plaquettes of their own cubes.
Each other event is measurable in the conditioning exterior. The same
complete polynomial $p$ remains in every conditional density.
Consequently the joint probability is bounded by the product of the
individual right-hand sides of (11). The Wilson action and the cofactor
need not factor between the cubes.

This iteration uses the intrinsic internal-action events in (11).
An event defined instead by excess over its conditional minimum in
(1) can depend on links of another block through that minimum. Such
events are not asserted to satisfy this product bound.

## 5. Explicit eventual cutoff for small internal action density

Fix $0<\delta\le2$. Suppose

\[
 \ell\ge1+\frac{16}{\delta},
 \qquad
 \beta\ge
 \max\!\left\{
  1,\ \frac{32\log\left[1800\,588^d\sum_{k=0}^{3}\binom3k\binom{2d-k+6}{6}\right]}{3\delta},
  \left[\frac{32(d+3/2)}{3\delta}\right]^2
 \right\}.
 \tag{12}
\]

Then the boundary term in (11), divided by the number of internal
plaquettes, is $8/(\ell-1)\le\delta/2$. Also

\[
 \log(1+\beta)\le\sqrt\beta,
 \qquad
 \log\left[1800\,588^d(1+\beta)^{d+3/2}\sum_{k=0}^{3}\binom3k\binom{2d-k+6}{6}\right]
       \le\frac{3\delta\beta}{16}.
\]

The first inequality follows at $\beta=1$ from $\log2<1$, and its
derivative comparison follows from $1+\beta\ge2\sqrt\beta$.
The excess action when the internal average is at least $\delta$
is at least

\[
 \frac\delta2\,6(\ell-1)^2\ell^2
 \ge \frac{3\delta L}{8}.
\]

Equation (11) therefore gives the fully quantitative bound

\[
 \boxed{
 \Pr_{\|p\|}\!\left(
   \frac{E_{\mathrm{internal}}}{6(\ell-1)^2\ell^2}
       \ge\delta\,\middle|\,\mathrm{exterior}\right)
 \le e^{-3\delta\beta L/16}.
 }
 \tag{13}
\]

At the prescribed $\beta=4\log N$, all constants and conditions in
(12) remain as written; impose additionally $\ell\le N-2$. In
particular (13) supplies a cutoff-independent local estimate with an
explicit eventual cutoff. This is an absolute-cofactor estimate,
irrespective of whether its total normalization is close to the signed
physical normalization.

For $\beta>0$, integration of (11) also gives

\[
 \mathbb E_{\|p\|}
 [E_{\mathrm{internal}}\mid\mathrm{exterior}]
 \le48(\ell-1)\ell^2+
   \frac{L\log\left[1800\,588^d(1+\beta)^{d+3/2}\sum_{k=0}^{3}\binom3k\binom{2d-k+6}{6}\right]+1}{\beta}.
 \tag{14}
\]

## 6. Full original source scope

The [complete one-link hopping polynomial][cubature] has quaternion
degree at most four. That statement is an identity of the full
Grassmann polynomial: every fixed undivided Majorana cofactor, with its
original constant source rows, has that same linkwise degree bound.
The complete array of these cofactors can therefore be used in (1)--(14)
with $d=4$, including a fixed maximum of weighted comass norms of all
degrees. Changing the mass changes coefficients but not this degree.
The theorem is consequently valid at $m=-1/2$ and throughout any mass
domain in which the chosen integrated absolute source is nonzero.

For a full two-clover single-history Ward reading at $N/3$ or its
centered neighbors, a particular link occurs in at most one of its two
disjoint clover supports. A fundamental clover leaf is linear in this
link, and its four leaves are added. Thus the complete reading, after
all its spatial sums and spinor contractions, admits $d=5$. The
derivative-clock subtraction is linear and preserves that degree.
The two original histories in a Ward determinant have independent link
variables; the degree bound per link remains five for the determinant
polynomial on their product space. Each history contributes its own
Wilson action to the same proof.

For the complete native heavy-spin residual at $m=-1/2$, use $d=7$
at the same separated clocks. The temporal-factor times
spatial-Wilson--Dirac term adds at most one temporal and one spatial
adjoint transport, on links of different directions. In the
curvature-difference term the transported curvature and transported
spinor contract by exact adjoint orthogonality; after this contraction
each remaining term adds at most one adjoint transport on a given
link. Thus a link has at most its degree-four cofactor, one fundamental
clover occurrence, and one degree-two adjoint transport. This is the
entire residual of the [native polynomial identity][native], not a
linearized gauge-field replacement. Its contact at temporal offsets
$0,1,-1$ is disjoint from the stated clocks. For a coincident source
the contact must be retained with its own degree count.

These statements retain all source components and all coincident
Majorana contacts already present in the full polynomial. They do not
replace it by a low-degree expansion in the gluino fields. Additional
source transport factors can be included with their actual quaternion
degree. An arbitrary retained RG history, hard branch indicator, or
nonpolynomial downstream source is not automatically a polynomial of
the same fixed degree. A normalized outgoing transition may be
integrated by its exact unit integral when the original terminal
restoration applies; this does not justify dropping an unintegrated
source-dependent transition.

## 7. Relation to existing suppliers and remaining signed step

The earlier [angular inverse-moment proof][inverse] contains a
qualitative polynomial cost for a vacuum Pfaffian relative to a chosen
nonzero reference. The [physical heat-bath construction][heatbath]
uses it for selected independent links, with an auxiliary repaired
reference in the application. The present argument supplies an explicit
constant for every complete polynomial cofactor, allows all selected
Wilson links to be coupled, and compares to the true conditional Wilson
minimum. It uses no inverse moment and remains valid at cofactor zeros.

The latest [fine staple-deficit estimate][staple] distinguishes excess
above a one-link Wilson optimum from the curvature of an individual
plaquette. Its alternating central-staple example remains valid. The
block theorem does not contradict it: (11) explicitly retains the mixed
boundary cost, and (13) requires a sufficiently large block before that
cost is less than the target internal action density.

The following quantities have not been bounded by (1)--(14): the ratio
of the absolute source normalization to its signed integral, the change
of a particular normalized current under a different source insertion,
the signed Ward numerator at $m=-1/2,\beta=4\log N$, or the actual
critical RG trajectory. The theorem is an unconditional local supplier
for the **absolute complete source law**. Those remaining signed and
relative requirements are not absorbed into its boundary term or its
polynomial cost.

[cubature]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b60044d8e748ff2e07d1adbd28cc37a30a53533a/n1/research/openai_november_reproduction_20261201/majorana_elimination/finite_wilson_link_cubature.md
[inverse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b60044d8e748ff2e07d1adbd28cc37a30a53533a/n1/research/openai_november_reproduction_20261201/majorana_elimination/angular_physical_inverse_moments.md
[heatbath]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b60044d8e748ff2e07d1adbd28cc37a30a53533a/n1/research/openai_november_reproduction_20261201/majorana_elimination/physical_ward_heat_baths.md
[staple]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b60044d8e748ff2e07d1adbd28cc37a30a53533a/n1/research/openai_november_reproduction_20261201/rg/FINE_WILSON_STAPLE_DEFICIT_TAILS.md
[native]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9a2f1dde337c2d8b9cfd75f07f4e14abcaa338ad/n1/research/november_b08_ward_sign_20261202/native_heavy_spin_residual.md
