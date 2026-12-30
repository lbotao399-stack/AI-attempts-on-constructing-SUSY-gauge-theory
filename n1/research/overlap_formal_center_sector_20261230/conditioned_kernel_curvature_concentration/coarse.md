# A lower tail for the microscopic curvature in a marked ball

Use SD = conditioned_exterior_signed_difference at commit 09ccd76a858ba8696a23f844847ec09f1d4e8987, with the receipt
pin and the same $\beta\asymp\log N$, $t=(a\rho^2)^{r/2}$,
four-AP half-overlap, fixed binary background, equal even sides
and original gauge law as in SD/README. Use the first matched node
$m_*$ and SD/ball's
$$
 W(x)=30\max_{p:\,p\cap B_4(x)\ne\varnothing}
                   \|1-\operatorname{Ad}U_p\|,\qquad
 \mathcal E_R(z)=\sum_{x\in B_{8R}(z)}W(x)^2 .
$$
Fix $0<c_1<c_2$ and an integer $c_1\beta\le R\le c_2\beta$.
All constants below can depend on this range and the trajectory.
At a fixed cutoff let $T^0$ denote either $\mathcal I$ or the full
protected event $\nu=2\chi r$ and let $T\subseteq T^0$ be its actual
retained event. Set $\eta_T=P_{T^0}(T)>0$, using the **clipped**
density at $t$. Thus $\eta_\mathcal I=1$. Let $\Pr_m$ be the
original matching of the two retained laws. Write $A_0=48\pi^2/25$.

There are constants $C,c,c'>0$ and an integer $n\asymp R^4$ fixed
by the ball design below such that for $0<v\le1$ on each side
$$
 \Pr_m\{\min_z\mathcal E_R(z)\le v^2\beta^2\}
 \le \min\{1,\eta_T^{-1}(C v)^n\}.                                \tag{N1}
$$
In particular for the full events the lower bound $c\beta^2$
holds simultaneously at every center except on probability
$e^{-c'\beta^4}$. This also follows for any retained law with
$-\log\eta_T=O(\beta^4)$, allowing $c$ to depend on that constant.
Without such a hypothesis a valid lower threshold with the same
exceptional probability is $c\beta^2\eta_T^{2/n}$.

Here is a version on a part of the **actual** protected remainder
without any loss involving $\eta_T$. Use precisely the eligible
exterior removals of PI/repair, as in SD, with uniform mask size
$o(\beta)$, regional tolerance $o(1)$ and no further cuts. Let
$\mathcal G$ be the event that for every candidate mask $J$,
$$
                     E_{\mathcal R(J)}(U)\le A_0/2
$$
in PI/geometry's incident cubes, at the original field. This
condition involves no spectral inverse or witness. Then
$$
 \Pr_m\{\mathcal G,\ \min_z\mathcal E_R(z)
                      \le c\beta(\log\beta)^2\}
                    \le e^{-c'\beta^4}.                            \tag{N2}
$$
No estimate that $\mathcal G$ has high probability is assumed.
A high-energy mask even far from the tested center can fail
this test. Both conclusions allow any rule for choosing a center,
in particular the actual majority-kernel probability at that field.
They concern the raw curvature cost in an upper trace inequality.
Divergence of this cost gives no lower bound on the trace.

## A real-cube integral for an analytic minor

Use $n$ real coordinates and their complexification. Suppose
$f(0)=1$, $f$ is holomorphic on a neighborhood of the closed
polydisk of radius $b>0$, and $|f|\le\exp(C_0 n\beta)$ there.
For $l=b/4$ or $l=b/(4\sqrt\beta)$ one has
$$
 \int_{[-l,l]^n}|f(x)|^{1/2}\,dx
       \ge\left(\frac{c\,l\log(b/l)}{\beta}\right)^n .             \tag{N3}
$$
Indeed truncate the Taylor series in **total degree** at
$d=\lceil C_1 n\beta/\log(b/l)\rceil$. By the polydisk coefficient
bound the error of the polynomial $p$ on the real cube is at most
$$
 e^{C_0 n\beta}\,(l/b)^{d/2}
             (1-\sqrt{l/b})^{-n}\le e^{-n\beta}
$$
for sufficiently large fixed $C_1$. Set
$g(\theta)=p(l\sin\theta_1,\ldots,l\sin\theta_n)
             \prod_j\cos^2\theta_j$ on the product circle.
The Fourier support lies in the integer $\ell^1$ ball of
radius $d+2n$. Its size is at most
$M=2^n\binom{d+3n}{n}\le(C\beta/\log(b/l))^n$ by counting
absolute frequencies and then signs. With normalized torus measure,
$$
 1\le\|g\|_\infty\le M\int |g|
                \le M\sqrt{\|g\|_\infty}\int |g|^{1/2}.
$$
The first inequality uses $g(0)=1$ and the second bounds each
Fourier coefficient by its $L^1$ norm. The last integral is
$(\pi l)^{-n}\int_{[-l,l]^n}|p(x)|^{1/2}\,dx$ by substitution.
The loss replacing $p$ by $f$ in the cube integral is at most
$(2l)^n e^{-n\beta/2}$, negligible compared with $(\pi l)^n/M$.
This proves (N3) without a dimension-dependent loss in the base.

## Sparse conditional integrals with all hard factors

For a center $z$ take all candidate links in one positive direction
with fixed transverse parities and tails in $B_R(z)$. Their number
$d_0$ is between positive constants times $R^4$, independent of $z$
if the parities are translated with the center. No two share a
face. Use any subset $S$ of $j=\lceil d_0/2\rceil$ of them,
$n=3j$. The choice concerns integration in one field before
matching. The sampled design in the matched experiment need not
equal, or avoid, this subset.

Fix all other links. At an admitted filling $U$ where each of the
six incident faces at every $e\in S$ has corrected fundamental
chord at most $a_0/\beta$, $a_0$ bounded, vary the selected links by
$$
 U_e(x)=U_e\exp\left(\sum_{k=1}^3 x_{e,k} T_k\right)
$$
for fixed orthonormal imaginary quaternion generators. On a small
fixed real cube $[-b,b]^n$ the changed faces stay in an arbitrarily
small fixed neighborhood of identity after correction, by choosing
$b$ small and $N$ large. In particular each bump convolution is
bounded below by a positive constant, by PI/README's original
continuous convolution positive at identity. All unchanged faces
are retained. The real index is unchanged along contraction by the
collar gap. The product Haar Jacobian is bounded below by $c^j$
in these coordinates.

Write $D(x)$ for the original massless operator and
$C_t(x)=\prod_{i=1}^{6V}\max(t,\sigma_i(x))$ once per skew
pair. Choose at zero orthonormal left and right singular frames
$U_>,V_>$ of the full complex matrix $D(0)$ for heights strictly
above $t$, with diagonal heights $\Sigma_>$. Define
$$
 f(x)=\det\!\left[\Sigma_>^{-1}U_>^\dagger D(x)V_>\right]
  \exp\left(\beta\sum_{p\text{ meeting }S}
  \operatorname{Tr}\left[(-1)^{B_p}(U_p(x)-U_p(0))\right]\right).
                                                                    \tag{N4}
$$
Use the empty determinant one. The frames are constant and
$f(0)=1$. The minor modulus on real inputs is bounded by
$(C_t(x)/C_t(0))^2$. Indeed the absolute determinant of this
compression before dividing by the starting heights is at most
the product of the same number of largest full singular values.
Flooring those and every remaining slot can only increase that
product times $t$ to the number of remaining slots. At zero there
is equality, and the full complex floored product is $C_t^2$.
No kernel of either chirality is discarded from $C_t$.

Let $F$ be the original gauge density times $C_t$, without the event
indicator. The divided factor $t^{-k}$ cancels within each event.
Thus on the real cube
$$
                   F(x)\ge c^j F(0)|f(x)|^{1/2}.                  \tag{N5}
$$
The exponent in (N4) uses the full fundamental trace so taking
its square root gives the actual Wilson factor ratio. Only the
Wilson exponential and the minor are continued. Extending the
collar bump through its wall is unnecessary.

### Cost of the complex extension

Use A = n1/research/overlap_adjoint_20261205 on main
2132234d97c878a75827fbc268fe8642d228f42d and
PI = protected_index_weight, 2e90ae4cc365489f5bd511cdacfdc84745e7ccce.
By A/marked_locality §§1–2 with inverse backward links there
is a fixed complex radius larger than $b$ after shrinking $b$
for the generator normalization. The adjoint generators of unit
imaginary quaternions have norm two. The Wilson estimate there
holds simultaneously on every varied link with the original
four flat spin signs and corrected adjoint collar. In particular
$\|1-H(x)^2/256\|<1023/1024$ in the polydisk for the mass-one
Hermitian Wilson stencil continued holomorphically. The series
for $D(x)$ has bounded norm and truncation at degree $C\log N$
in $H(x)$ gives norm error $\le N^{-40}$. We only use the
series on complex arguments, without a self-adjointness claim.

Subtract that truncation at zero. Every noncancelling path
involves a varied link, so the image of the difference lies
on sites within $C\log N$ of the endpoints of $S$. The rank
is $O((R+\log N)^4)=O(n)$, even when the collar constants
are large. Thus the matrix inside the determinant of (N4)
is the identity plus a rank $O(n)$ change plus an error of
norm at most $2N^{-40}/t$. Its norm is at most $C/t$. All
but $O(n)$ singular values are at most $1+2N^{-40}/t$ by
min–max. Since $t^{-1}\le N^2$ eventually and
$\log(1/t)=O(\beta)$, the log modulus of the determinant
is bounded above by $C n\beta+O(VN^{-40}/t)$. The complex
plaquette traces are uniformly bounded, and at most $6j$
faces meet $S$. This proves the hypothesis of (N3).

## Integrating and accounting for removals

For either $l$ of (N3), if the full real cube remains inside
the conditioning event, (N3)–(N5) give
$$
 \int_{\text{event}} F\,dU_S
       \ge F(0)\left(\frac{c\,l\log(b/l)}{\beta}\right)^n .        \tag{N6}
$$
This is an estimate of the conditional normalization at the
given exterior, with $dU_S$ product probability Haar. There
is no assumption of independence under the determinant.
For the full index event use $l=b/4$.

For (N2) the starting field is in $\mathcal G$ and retained.
Take $l=b/(4\sqrt\beta)$. On the real cube each corrected
chord changes by at most $C/\sqrt\beta$. For every candidate
mask $J$, the regional energy is the squared norm of a list
of chords with the fixed square-root weights including the
quarter fractions. Its square root thus changes by at most
$C\sqrt{|J|/\beta}=o(1)$ uniformly, by the incident-cube
count of PI/geometry §4. Even after varying $S$, a putative
minimal witness on $J$ has regional energy $o(1)$ by
PI/repair (R1), whereas the current field has energy at most
$A_0/2+o(1)$. Such fillings agreeing off $J$ violate
PI/geometry (G2), since their index difference is at least
four. Thus (N6) holds on the **retained** event with this
smaller cube, irrespective of nonlocal inverse tests in the
witness definition. It is unnecessary for the entire cube
to stay in $\mathcal G$ itself.

At each varied link choose one incident corrected face. Since
the links share no face, requiring every such face to have
chord $\le u$ costs Haar volume at most $(C u)^n$ conditional
on the other links, by three-dimensional Haar balls. Apply
(N6) at every starting filling with all six incident chords
$\le u$ on each varied link, $u\le a_0/\beta$, additionally
requiring $\mathcal G$ when using the smaller cube. The bound
on its density is uniform at that exterior. Integrating over
the restricted volume gives conditional probability at most
$$
                  \left(\frac{C\beta u}{l\log(b/l)}\right)^n .     \tag{N7}
$$
Zero normalizations carry no mass. In the smaller-cube case
this is a joint event with $\mathcal G$ under the retained
law, not a law conditioned further on $\mathcal G$.

For each candidate link based at $x$, any one of its incident
corrected chords exceeding $u$ implies $W(x)\ge c u$.
Indeed a corrected $SU(2)$ element of eigenangles $\pm\theta$
has chord $2\sin(\theta/2)$ and adjoint chord $2|\sin\theta|$.
The original support has chord at most $1/120$. The candidate
tails are distinct. Consequently if $\mathcal E_R(z)\le c_3 d_0 u^2$
for sufficiently small fixed $c_3$, at least $j$ candidate
links have all incident chords $\le u$. Take the union over the
$\le2^{d_0}$ possible subsets and all $V$ centers.

For the full events choose $u=C_2 v/\beta$ with $C_2$ large
enough that $c_3d_0 u^2\ge v^2\beta^2$, taking $a_0\ge C_2$.
Integrate (N7) first under the full single law. Restricting
to $T$ can increase the probability by at most $\eta_T^{-1}$.
For the smaller cube take $u=c_4(\log\beta)/\beta^{3/2}$
and apply (N7) directly under the retained law. In both cases
the first matched marginal has density at most $q^{m_*}/P(m_*)$
against its own retained law, where $\log(q^{m_*}/P(m_*))=o(n)$
by CM/probes (P1) as used in SD. Also $\log V=o(n)$ and
$d_0=O(n)$. Absorb the resulting factors into $C^n$ in
(N1), or take $c_4$ sufficiently small in (N2). These steps
prove the claims.

For example, at the radius $\lfloor\beta\rfloor$ of SD/root (R3),
a fixed upper threshold on the raw $\mathcal E_R$ cannot hold
with appreciable probability on the full protected law even at
a majority-kernel origin. For the prescribed removals the same
conclusion holds on $\mathcal G$ in the sense of (N2), or
globally with the retained-mass hypothesis in (N1). Positivity
of $\eta_T$ alone supplies no such quantitative hypothesis.
No smoothing of the actual weight, sea mass, or change of
conditioning event across spectral heights enters the result.

## How small a ball already costs a constant?

Here is a sharpening by boundary dimension. In this section take
$\beta^{2/3}\le R\le\beta$ integral, with the same law at height
$t$ and $n\asymp R^4$ real coordinates. Uniformly for $0<v\le1$,
$$
 \Pr_m\left\{\min_z\mathcal E_R(z)
            \le v^2 R^6/\beta^4\right\}
       \le\eta_T^{-1}(Cv)^n.                                       \tag{N8}
$$
Under the same restriction hypotheses as (N2),
$$
 \Pr_m\left\{\mathcal G,\ \min_z\mathcal E_R(z)
            \le c R^6(\log\beta)^2/\beta^5\right\}
       \le e^{-c' R^4}.                                            \tag{N9}
$$
The constants can depend on the fixed trajectory.

For the only new rank estimate use the coordinate cube of
radius $R+2$ containing every changed stencil endpoint. Write
$H_x,H_0$ for the perturbed and original Wilson matrices here.
The image of the degree $k$ polynomial difference lies in
$\sum_{j<k}H_x^j\operatorname{ran}\mathbf1_{\rm cube}$ by
telescoping, before the common chirality multiplier.
Since $H_x$ has range one, applying it once to this cube
space stays inside that space plus its one-step outer shell.
Induction therefore puts the image in the cube space plus
at most $k$ powers of $H_x$ applied to the **one** shell space.
Thus its rank is at most $C(R^4+kR^3)$, with no gapped
spliced field. This uses the same finite-range principle
as the boundary count in SD/coarse (K4).

Take $k=O(\log N)$ as above. In (N3)–(N7) the holomorphic
log bound becomes $C n\beta^2/R$. Replace the degree parameter
$\beta$ in the Taylor count and the numerator of (N7) by
$\beta^2/R$. The Wilson exponential still costs $O(n\beta)$.
For (N8) choose $u=C_2 v R/\beta^2$, and for (N9) choose
$u=c_4 R(\log\beta)/\beta^{5/2}$. Both remain $O(1/\beta)$.
The choices of the two real cube widths are unchanged, so the
geometric safety argument still holds. Since
$\log V+m_*\log q=o(R^4)$, the same unions and restriction
costs give (N8)–(N9).

For example fix $H\ge1$. If
$\log(1/\eta_T)\le C_0\beta^{8/3}$, then with probability
at least $1-e^{-c_H\beta^{8/3}}$ **every** center has
$\mathcal E_R>H$ for $R=\lceil C_H\beta^{2/3}\rceil$.
Indeed take $v$ sufficiently small to absorb the loss and
then $C_H$ large enough. Thus the usable energy radius
in SD/root (R3) is smaller than $R$ throughout this event.
On $\mathcal G$ the analogous joint failure probability is
at most $e^{-c'\beta^{10/3}}$ at $R=\lceil\beta^{5/6}\rceil$
by (N9), without any estimate on retention. Neither statement
controls the alternate kernel-mass clause of (R3).
