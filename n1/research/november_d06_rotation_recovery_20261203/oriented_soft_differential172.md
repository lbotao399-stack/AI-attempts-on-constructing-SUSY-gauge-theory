# R172: dimension-free clipped bounds for the original oriented soft differential

D06 Issue #300 / PR #303, operator Renko6626, native ChatGPT Astra,
original Wilson–Majorana spatial P / thermal AP. Immutable parent
819da2414083d24bdc9bfaa2db5f4513d02b82bc, frozen D06 criterion
496b64b7c802cf87e13431a8b22630ea45a352a2, main
52a9291dbb3077dcd2d2dfcbed268db7a7305864. Correct A=-CD and
Z>0 of R170 are kept. This is an all-field derivative estimate
and a conditional normalized bound, not a proof of the physical
clipping margin, tuned sources, or H4.

## 1. Smooth orientation; exact resolvent cancellation at zeros

Write H=γ5 D, Hermitian for each real mass profile and gauge field;
singular values of D are the absolute eigenvalues of H, with actual
skew pairs s_i, i=1,…,n=6V. Let P be the exact original oriented
Pfaffian, with |P|=∏s_i, G=D_{v,ℓ}=∏g_v(s_i),
g_v(s)=(s^(2ℓ)+v^(2ℓ))^(1/(2ℓ)), and r_v=P/G. The reference law
ν_v is the original positive gauge weight times G, normalized by
Z_v. At v>0, G is positive smooth on all fields, and r_v is smooth
and bounded in [-1,1], preserving sign and exact zeros of P.
For a real tangent J=H' (including actual link or mass changes),
f_v(x)=v^(2ℓ)/(x^ℓ+v^(2ℓ)), the exact differential is
\[
      G\,d r_v[J]=\tfrac12\operatorname{Tr}
        \big[(P H^{-1})f_v(H^2)J\big].                       \tag{1}
\]
At an invertible field differentiate log |P|=(1/4)Tr log H² and
log G=(1/(4ℓ))Tr log(H^(2ℓ)+v^(2ℓ)); trace derivatives do not
require the tangent to commute with H. Their difference is
half the indicated soft resolvent. The matrix P H^-1 equals
the polynomial Pfaffian adjugate times the fixed onsite factors
(-Cγ5) in these conventions. Formula (1) uses this polynomial
extension at singular fields; it never calls an inverse there.
One can check equality on invertible matrices in the full Hermitian
charge-compatible linear space and extend by continuity along every
actual real gauge/mass tangent. Invertibles are dense there (the
positive homogeneous mass direction makes the determinant polynomial
nonzero even for a fixed gauge field). This does not set the derivative
to zero at a simple Pfaffian crossing.

For any bounded gauge B, E_{ν_v}r_v=Z/Z_v>0 and exactly
\[
   E_P B-E_{\nu_v}B=
   \frac{\operatorname{Cov}_{\nu_v}(B,r_v)}{E_{\nu_v}r_v}.
\]
For fixed zero-sum displacement-weighted angular B this is the
entire normalized even comparison as in R171. Generic pair
covariances require the additional disconnected normalization
correction of R170. We do not assert that the remaining oriented
covariance is small.

## 2. Small-pair product turns the derivative into a bounded effective rank

Use an independent sharp comparison scale u, M_u=∏max(s_i,u).
Let q=v/u≤1/4, κ=(2q)^(2ℓ), and let 
\[
 S_1=(P/M_u)H^{-1} f_v(H^2),\qquad
 S_2=P/(\sqrt{M_uG})\,H^{-1} f_v(H^2).
\]
Both are understood in the polynomial sense at zeros.
Write a_i=s_i/max(s_i,u), b_i=s_i/g_v(s_i)≤1. Also a_i≤1/2
on the small pairs s_i≤u/2. Let there be h such pairs.
For a small pair the absolute S_1 multiplier is at most
u^-1 2^(1−h): a_i/s_i≤1/u and the h−1 other small
factors are at most 1/2. For S_2 its squared multiplier is
at most (uv)^-1 2^(1−h): a_i b_i/s_i²≤1/(uv) and the other
products a_j b_j preserve the same suppression. Consequently the
Hilbert–Schmidt contributions on the *entire* small set cost
C/u and C/sqrt(uv), respectively, since h·2^(1−h) is bounded
and each singular appears twice. This is not a claim that small
rank is likely. Empty small blocks give zero. On the higher
dyadic band 2^(j−1)u<s≤2^j u, j≥0, each multiplier of either
matrix has modulus ≤C u^-1 κ 2^(-2ℓj), because f_v has that
bound, a_i/s_i≤1/u, and b_i/s_i≤2/u. The entire high
Hilbert–Schmidt bound is C sqrt(n)κ/u.
These estimates use the true sign/zero saturation in (1), followed
by absolute estimates; they do not bound an unweighted inverse.
They extend through zeros by continuity (or fixed-frame paired limits
keeping threshold ties in the stated band).

## 3. Rooted Wilson improvement and actual normalized gradient

Let W be the positive covariant spin-scalar Wilson Laplacian part
of D, B_W=W+β^-1, and assume real mass profiles |m_x|≤c_0/β
and β comparable to log N, side lengths comparable. The genuine
unitary hop heat kernel domination yields
Tr E_x* B_W^-2 E_x≤C(1+log β) uniformly on every field and the
original real seam. This is the absolute hopping/periodic scalar
Fourier proof in R129 form_score129.md at the parent; the diagonal
periodic zero term is O(β²/V), and the remaining four-dimensional
shell sum is logarithmic. Since Re D=W+m, 
\[
 \|B_W^{1/2}\mathbf1_{|H|\le s}\|^2\le C(s+\beta^{-1})
\]
by Cauchy–Schwarz on this spectral subspace. For the original
real link tangent (three Lie algebra axes per link, from a fixed
orthonormal convention) and additive mass components let η be
the Euclidean array of direction coefficients. The stencil gives
\[
 \|B_W^{-1/2}J(\eta)B_W^{-1/2}\|_{\rm HS}
       \le C\sqrt{1+\log\beta}\|\eta\|_2 .
\]
Indeed Hermiticity and a_i a_j≤(a_i²+a_j²)/2 in the
B_W^-1 eigenbasis bound its square by Tr B_W^-2 J²; bounded
stencil incidence gives J²≤C∑|η_i|² E_i E_i* as forms on the
fixed finitely many local support sites per direction. These
are all-field estimates, not transfers of a signed mass window.

Sandwich S_1,S_2 separately by B_W^1/2 in each previous band.
Their Hilbert–Schmidt bounds cost at most C(u+β^-1) for the
small block and C(2^j u+β^-1) for a high block, summable against
2^(-2ℓ j). Duality of the trace in (1) and the Euclidean tangent
norm then gives the pointwise full gradient estimates
\[
 \begin{split}
 \frac{G}{M_u}\|\nabla r_v\|_2
 &\le C (u+\beta^{-1})\sqrt{1+\log\beta}\,
                \frac{1+\sqrt n\,\kappa}{u},\\
 \sqrt{\frac{G}{M_u}}\|\nabla r_v\|_2
 &\le C (u+\beta^{-1})\sqrt{1+\log\beta}
         \left[\frac1{\sqrt{uv}}+\frac{\sqrt n\,\kappa}{u}\right].
 \end{split}                                                 \tag{2}
\]
One may discard the rooted improvement and replace the factor
(u+β^-1)√(1+log β) by C by using the direct bounded-incidence
Hilbert–Schmidt estimate for J alone. All bounds refer to complete
mass/link Euclidean arrays, not a hidden sum of single-link suprema.
By continuity finite derivatives on actual gauge paths obey (2)
at all zeros; at a spectral threshold one can equivalently use the
whole-matrix estimates whose constants do not depend on the split.

In the actual normalized positive law, the right side of the
first bound times Z_u^sharp/Z_v bounds E_{ν_v}||∇r_v||_2, and the
square of the second times Z_u^sharp/Z_v bounds its second moment.
If the original physical clipping ratio B_u=Z_u^sharp/Z is
bounded (open at tuned mass), Z_v≥Z_abs≥Z so this adds no volume
price. At u=λa, a~N^-1/2, v0=(log N)^2/N_min and ℓ=5,
sqrt(n)κ goes to zero. In particular the first-moment price
is O(√logβ/(βu)) and the square-root second-moment price is
O(√logβ/(β sqrt(uv0))), without the crude v0^-1 or volume
rank. These still do not pay the actual centered angular
covariance: no mixing/Poisson estimate for this deep law,
held-law comparison, or physical large-support norm is supplied.
See the companion relative-tangent estimate for what more would help.

## 4. Sharper single marked link/site bound

The independent oriented lane also obtained the no-log bound for
an actual single unit size mass site or gauge link direction J_e:
\[
 \frac{G}{M_u}|d r_v[J_e]|
       \le C(v+\beta^{-1})/u,\qquad
 |d r_v[J_e]|\le C(v+\beta^{-1})/v .                              \tag{3}
\]
Use the same all-field rooted heat proof for
||B_W^-1/2 E_x||≤C (the first inverse has no borderline log).
For a unit one-link or mass-site derivative J_e, this gives
trace norm ||B_W^-1/2 J_e B_W^-1/2||_1≤C. Split H at v and
in dyadic bands above v. The coefficient magnitude for
S_1 is bounded bandwise by u^-1 sup f_v by the first
clipped complementary factor, with geometric tail 2^(-2ℓj);
for \(r_v H^{-1}f_v(H^2)\) it is instead v^-1 sup f_v
because \(s/g_v(s)\) cancels the chosen pair, keeping all
other factors ≤1. In each band the rooted operator sandwich
costs at most C(2^j v+β^-1) times the coefficient, and
the dyadic series converges with C(v+β^-1) for ℓ≥1.
Trace duality proves (3), including singular fields by
continuity. The first bound gives normalized
\(\int G |d r_v[J_e]|e^{-E}/Z\le C {\cal B}_u(v+\beta^{-1})/u\).
This does not permit freely summing all local directions at
the same constant or omitting their physical profiles.

For homogeneous m the same lane obtained an annealed improvement:
for any fixed unit one-link or mass-site direction and ℓ>1,
\[
 \frac1Z\int G |d r_v[J_e]| e^{-E}\,dU
     \le \frac{C\mathcal B_u}{u}\big[(v+|m|)^2+V^{-1}\big].
                                                                    \tag{4}
\]
For this use a spatially averaged trace, not an arbitrary exterior.
Let Π_s=1_{|H|≤s}. By Re D=W+m its eigen-subspace satisfies
Π_s W Π_s≤(s+|m|)Π_s, so min-max bounds rank Π_s by
#{W≤s+|m|}. At t=(s+|m|)^-1 the real-seam heat trace
domination gives ≤C[V(s+|m|)^2+1] on comparable four-dimensional
tori (periodic Fourier modes, including the zero mode). For
s+|m|=0 use the t→∞ bound. On each dyadic band based at v
the local trace pairing of S_1 with J_e is bounded by u^-1 sup f_v
times a fixed sum of
\(\sqrt{\operatorname{Tr}E_x^*\Pi_sE_x\,\operatorname{Tr}E_y^*\Pi_sE_y}\)
for the finitely many touched sites x,y, with s the higher band edge.
Under µ_u translation invariance (restoring the seam by site signs,
as in R171) and arithmetic–geometric mean replace its expectation
by the normalized rank bound. Sum 2^(-2ℓj)[(2^j v+|m|)^2+V^-1]
for ℓ>1. This uses no mass tuning, determinant lower bound, or
directional eigenfunction localization. It is not a simultaneous
all-link bound or an estimate after fixing an arbitrary exterior.
