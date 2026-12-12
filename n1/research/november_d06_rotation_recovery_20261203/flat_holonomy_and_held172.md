# R172: a true flat holonomy obstruction and an auxiliary held-sign check

D06 Issue #300 / PR #303, Renko6626, original Wilson–Majorana. Immutable
parent 819da2414083d24bdc9bfaa2db5f4513d02b82bc. The first example is
an actual pointwise Wilson obstruction to a specified diagonal
mass-tangent shortcut, not a signed averaged or continuum failure.
The second is an explicitly auxiliary sign-covariance model.

## 1. A curvature-flat thermal field need not have a relative mass tangent

Keep a length-N AP temporal seam, N≥2, periodic spatial fermions,
spatial links identity and constant temporal fundamental link
\(\exp(i\pi\sigma_3/(2N))\). All plaquettes are identity. The
temporal adjoint hop has eigenvalues 1 and exp(±iπ/N); its
Polyakov axis eigenvalues are 1,-1,-1. The temporal AP momenta
include ±π/N. On each of the two transverse color/momentum slots
choose the opposite momentum ±π/N to the adjoint phase. With
spatial zero momenta the complete covariant shifts are all 1 on
these modes: their Wilson term and naive term vanish. Thus for
any homogeneous positive m the *original* D=m I on that subspace,
H=mγ5 and J=dH/dm=γ5. The mass derivative diagonal in either
chirality has modulus 1 at |λ|=m. There are eight such spin/color/
momentum singular slots (four skew pairs), and when m→0 these
defeat any uniform bound |〈ψ,Jψ〉|≤C|λ|. This is a pointwise
obstruction even with perfectly flat curvature and on the actual
thermal graph. It is not a simple Pfaffian zero witness or a
constraint on the probability of these holonomies.

Flat commuting SU(2) holonomies do not by themselves exhibit a real-m
Pfaffian sign flip. Diagonalize adjoint color phases and use the
corresponding twisted momenta including the actual spin seam. At
each momentum-color label the four-spin determinant is the
square of \(s(p)^2=(m+W(p))^2+\sum_\mu\sin^2 p_\mu\).
The product of these \(s(p)^2\) over labels is a nonnegative
real polynomial of m whose square is P(m)^2. The real polynomial
identity therefore identifies P with this product everywhere
after the fixed positive large-m orientation; zeros, which have
even order in this product, do not flip it. For m≥-1,
\(s(p)^2=m^2+2(1+m)\sum x_i+2\sum_{i<j}x_i x_j\ge m^2\),
where \(x_i=1-\cos p_i\), including the twists.
If m≠0 in this range then
\(0\le1-r_v\le(n/(2\ell))(v/|m|)^{2\ell}\), by the product
and log(1+x)≤x. No sign statement is inferred on nonflat fields.
This also distinguishes the R171 flat sharp seam-count example
from an oriented sign comparison.

## 2. Strong fine gaps and the full clipping radius can leave a held sign term

On a periodic abstract four-dimensional lattice with N divisible
by four, take a held phase Z_0=± with probabilities 3/4 and 1/4.
At +, choose a held uniform axis i and uniform t∈{0,1,2,3};
let \(m_x=\cos(\pi(x_i+t)/2)\). At - take m_x=0. Given
these held variables let the fine η_x be independent centered
Gaussians with variance β^-1, and put q_x=m_x+tanh(η_x).
These are bounded translation- and jointly hypercubic-covariant
marks under the full law. Each held fine law is exactly product
with local Gaussian gradient gap β. Design an oriented one-pair
weight P=Z_0 u independent of η (optional rigid spectators cancel),
and set D_{v,ℓ}=g_v(u) constant. The clipped ratio B_u=2 at the
comparison radius u, even if u=λa; r_v=Z_0 ρ, ρ=u/g_v(u),
so every fine derivative of r_v is zero.

Use the fixed zero-sum same-radius pair difference
\(B=q_0(q_{(2,0,0,0)}-q_{(1,1,1,1)})\). One may average
over its hypercubic orbit without changing the following numbers.
The + phase autocovariances of m at those two displacements are
1/4 and 0, respectively (averaging t gives (1/2)cos(πh_i/2),
then average the four axes). In the - phase the mean pair
difference is zero. The distinct fine noises have zero mean
and do not contribute. Thus E_ν r=ρ/2, Cov_ν(B,r)=3ρ/32,
and the signed angular difference is exactly 3/16. Equivalently
all of it is in the covariance of the two held means,
\( \operatorname{Cov}(E[B\mid\mathrm{held}],E[r\mid\mathrm{held}])\),
with zero conditional covariance on every fine fiber.
This auxiliary model is not Wilson–Majorana, and it does not
assert that any Wilson exterior exhibits this effect. It says
why one cannot omit a held-law estimate merely from strong
fine conditional control and even a bounded physical radius.
