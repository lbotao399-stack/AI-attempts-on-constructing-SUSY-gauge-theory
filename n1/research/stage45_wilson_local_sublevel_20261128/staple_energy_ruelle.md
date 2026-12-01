# Joint staple-energy tails in the original compact Pfaffian laws

Use the original adjoint Wilson–Majorana gauge laws from the
[local sublevel calculation](local_pfaffian_sublevels.md), with
\(W=M\) or \(W=|p|\). Let \(b_\ell\in\mathbb R^4\) be the
fundamental quaternion staple of one positive link \(\ell\),
holding the other links fixed. Define
\[
 E_\ell=|b_\ell|-\langle b_\ell,U_\ell\rangle_{\mathbb R^4}
       =|b_\ell|(1-\cos\theta_\ell),
\]
where \(\theta_\ell\) is the angle to \(b_\ell/|b_\ell|\) when
the staple is nonzero. At a zero staple set \(E_\ell=0\).
This is the actual excess Wilson action obtained by varying
just that link about its conditional action minimizer.
It includes the fundamental center sign.

There is an absolute \(C\), independent of the volume, exterior
links, coupling and bare mass, such that
\[
 \mathbb E_{\nu_W}\left[e^{\beta E_\ell/2}\mid U_{\ell^c}\right]\le C .
 \tag{1}
\]
The conditional law is evaluated whenever its original denominator
is positive. Indeed let \(B=\beta |b_\ell|\), \(s(B)=(1+B)^{-1/2}\)
and \(F_{s(B)}(W)\) be the supremum of its weight on the
fundamental radius-\(s(B)\) cap at the staple direction.
The expectation in (1) is the ratio of integrals with factors
\(e^{-(B/2)(1-\cos\theta_\ell)}\) and
\(e^{-B(1-\cos\theta_\ell)}\).
The exact one-link normalizer comparison in the local sublevel
theorem bounds these integrals within constant multiples of
\(s(B/2)^3F_{s(B/2)}(W)\) and \(s(B)^3F_{s(B)}(W)\), respectively.
One has \(s(B/2)/s(B)\le\sqrt2\).
The single-link cap polynomial extrapolation controls the growth of
\(F_s(W)\) by a fixed constant times the fourth power of the
radius ratio. For \(M\) this is applied to each saturation
coefficient before taking the maximum. This proves (1).

## Joint tails for arbitrary link sets

Connect two positive links in a graph if some original plaquette
contains both. Each vertex has degree at most \(18\): a link has
six incident faces, each with at most three other links.
For a set \(J\) with no such adjacency, every \(E_\ell\)
depends among the selected links only on \(U_\ell\).
Conditioning on all the remaining links before integrating one
selected link therefore gives, by (1) and iteration,
\[
 \mathbb E_{\nu_W}\left[
       e^{(\beta/2)\sum_{\ell\in J}E_\ell}\mid U_{J^c}\right]\le C^{|J|}.
 \tag{2}
\]
This iteration keeps the full Pfaffian weight in each conditional
expectation. It does not assume independence of the retained links.

Color an arbitrary \(J\) into \(D=19\) sets of that type.
Hölder and (2) give the volume-independent rooted cost
\[
 \mathbb E_{\nu_W} e^{(\beta/(2D))\sum_{\ell\in J} E_\ell}
       \le C^{|J|/D}.
 \tag{3}
\]
In particular the probability that every link in \(J\)
has \(|b_\ell|\ge b_*>0\) and \(\theta_\ell\ge\eta>0\) is at most
\[
 \min\{1,C^{|J|/D}
       \exp[-\beta b_*(1-\cos\eta)|J|/(2D)]\}.
\]
For the intrinsic link derivative of the normalized Wilson action,
\(\|\nabla_\ell S_W\|^2=|b_\ell|^2\sin^2\theta_\ell\le12 E_\ell\)
using the unit-quaternion metric and \(|b_\ell|\le6\).
The same exponential moment consequently holds for
\(\sum_{\ell\in J}\|\nabla_\ell S_W\|^2\) with its exponent divided by
twelve. These are simultaneous estimates in the original envelope
or absolute-Pfaffian law, including the antiperiodic seam.
They concern one-link excess energies, so a configuration can
have zero excesses and nonzero plaquette curvature. The estimates
do not bound low Wilson pivot parity or the signed physical
normalization.
