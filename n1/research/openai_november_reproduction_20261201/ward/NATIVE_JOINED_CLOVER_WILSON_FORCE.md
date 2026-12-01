# Joined electric–magnetic vector remainder: exact Wilson-force and holonomy-commutator reduction

This concerns the Clifford-vector part of the native once-improved disjoint Ward remainder \(m\chi+L+K\), with the original electric and magnetic members of the four-leaf clover both present. It does **not** assert cancellation of the full mass-differentiated electric anticommutator or of the virtual Ward contact. The source there has an additional pin/contact structure. The present separation gives a literal lattice gauge Schwinger–Dyson substitution for one physical piece, and a sharp free on-shell test of what can remain.

## Flat lattice symbols and the physical one-gluon pole

Use the actual lattice spacing as the length unit. Use midpoint coordinates for links, oriented \(\mu\nu\) elementary plaquettes, and the standard color components of the real adjoint traceless part; choose a common normalization in which the linearized elementary plaquette is
\[
 f_{\mu\nu}^{\,1}=i(h_\mu A_\nu-h_\nu A_\mu),\qquad
 h_\mu=2\sin(p_\mu/2),\quad c_\mu=\cos(p_\mu/2).
\]
The complete four-leaf clover has \(F_{\mu\nu}^{\,1}=c_\mu c_\nu f_{\mu\nu}^{\,1}\). The centered site divergence
\(J_\nu=\sum_{\mu\ne\nu}\nabla_\mu F_{\mu\nu}\) is the coefficient of the native Clifford-vector channel, up to the original common curvature and spin normalization. Its centered derivative has multiplier \(i h_\mu c_\mu\), so
\[
 J_\nu^{\,1}
  =i c_\nu\sum_\mu h_\mu f_{\mu\nu}^{\,1}
    -\frac i4 c_\nu\sum_\mu h_\mu^3 f_{\mu\nu}^{\,1}.
 \tag{1}
\]
The first term is the outgoing–incoming, center-averaged linear Wilson gauge force, with sign specified below. This equality joins all four temporal and spatial directions; it is not the replacement of the isolated time-paired anticommutator by a divergence.

On a physical free transverse Wilson Maxwell pole use \(h\cdot A=0\) and \(\sum_\mu h_\mu^2=0\). At real nonzero spatial momentum and upper time pole \(p_0=iE_b\), \(4\sinh^2(E_b/2)=|\widehat{\boldsymbol p}|^2\); the lower pole is treated by changing the sign of \(p_0\). Equation (1) implies
\[
 J_\nu^{\,1}=\frac{c_\nu}{4}\left[
       \left(\sum_\mu h_\mu^4\right)A_\nu-
       h_\nu\sum_\mu h_\mu^3 A_\mu\right].
 \tag{2}
\]
The native even Wilson remainder \(L^1\) vanishes **on this gauge pole** because its common discrete Laplacian multiplier is \(-\sum_\mu h_\mu^2\). The linear cubic Clifford component of \(K\) vanishes identically, even off shell, by the complete linear four-leaf Bianchi identity. Thus the electric plus magnetic sum has quartic order in small free on-shell gauge momentum, compared with the individual clover linear order. But it does not vanish exactly: at \(\boldsymbol p=k e_3\), \(A=A_1e_1\), (2) gives \(J_1^{\,1}=h_3^4 A_1/2\), on both gauge poles. The native Clifford row there is \(\gamma_1\), invertible before projection to a spin readout. The bare \(m\chi\), complete interacting transfer, and coincident source insertions are not included in this pole claim. In particular this cancellation of a joined divergence does not imply that the electric principal mark vanishes on transverse fields.

## Covariant local decomposition on the original compact field space

Let \(t^a=i\sigma_a/2\), let \(\mathscr D_{x,\nu}^a\) be left variation \(U_\nu(x)\mapsto e^{st^a}U_\nu(x)\), and put
\[
 S_g=\beta\sum_p(1-\tfrac12\Re\operatorname{tr}U_p),\qquad
 G_\nu^a(x)=-(4/\beta)\mathscr D_{x,\nu}^a S_g .
\]
In this convention the quadratic term of \(S_g\) is
\(\tfrac{\beta}{8}\sum_{\mu<\nu,a}(f_{\mu\nu}^{\,1,a})^2\), so \(G_\nu^1\) at the link midpoint is \(i\sum_\mu h_\mu f_{\mu\nu}^{\,1}\). If the original action uses a common alternate plaquette factor, \(4/\beta\) is replaced by the inverse of its quadratic Hessian coefficient. Denote by \(M_\nu\) the site average of a link-tail-based adjoint mark at \(x\) and the incoming mark at \(x-\hat\nu\), the incoming mark being transported to \(x\). Its linear multiplier in midpoint coordinates is \(c_\nu\).

Take for \(f_{\mu\nu}(x)\) the same elementary oriented plaquette adjoint vector at base \(x\), now nonlinearly, setting \(f_{\nu\mu}=-f_{\mu\nu}\) at that base (the opposite word is the inverse based plaquette). On \(\nu\)-link-indexed families with tail-coordinate transport \(T_\mu\), put \(\Delta_\mu=T_\mu+T_\mu^\dagger-2\) and
\[
 \mathcal R_\nu=\tfrac14 M_\nu\sum_{\mu\ne\nu}
                           \Delta_\mu(1-T_\mu^\dagger)f_{\mu\nu}.
\]
The elementary negative shift re-centers a plaquette pair at the \(\nu\)-link midpoint; its linear multiplier relative to the plaquette midpoint is \(i h_\mu\). The correction nevertheless has a simple **exact** definition:
\[
 \mathcal N_\nu=\frac12\sum_{\mu\ne\nu}
    [\nabla_\mu,M_\nu](1+T_\mu^\dagger)f_{\mu\nu},\qquad
 J_\nu=M_\nu G_\nu+\mathcal R_\nu+\mathcal N_\nu .
 \tag{3}
\]
Indeed the four clover leaves are exactly
\[
 F_{\mu\nu}=\tfrac14(1+T_\nu^\dagger)(1+T_\mu^\dagger)f_{\mu\nu}.
\]
The fourth leaf at \(x-\hat\mu-\hat\nu\) is based back at \(x\)
along the vertex path \(-\nu,-\mu\). The alternative path
\(-\mu,-\nu\) differs by the fourth plaquette itself, which
commutes with its own skew part. These are equalities of the
literal oriented group words and the adjoint transports, not
linear stencils imposed on the nonlinear clover.

The same exact compact calculation gives
\[
 G_\nu(x)=\sum_{\mu\ne\nu}(1-T_\mu^\dagger)f_{\mu\nu}(x).
\]
For each \(\mu\) the varied positive \(\nu\)-link appears inversely
in the outgoing plaquette at \(x\), with derivative
\(-\beta f_{\mu\nu}(x)/4\), and positively in the adjacent
plaquette at \(x-\hat\mu\), with color derivative
\(\beta T_\mu^\dagger f_{\mu\nu}(x)/4\). If the representative chosen
in the action has the opposite face orientation, use
\(\Re\operatorname{tr} U_p=\Re\operatorname{tr} U_p^{-1}\).
This also applies on the temporal link and across a gauge-periodic
seam before any redistribution of the fermionic AP sign.
Finally \(T_\mu T_\mu^\dagger=1\), so the Laurent identity
\[
 \nabla_\mu(1+T_\mu^\dagger)/2
 =(1+\Delta_\mu/4)(1-T_\mu^\dagger)
\]
is exact on the native gauge links. Commuting the \(\nabla_\mu\)
through \(M_\nu\) proves (3).

Each term of \([\nabla_\mu,M_\nu]\) is a difference of two
unitary adjoint transports along the two orders of a length-two
path, with common ends. Their ratio is a single plaquette or its
inverse, based at the start. Thus the correction in (3) is literally
a plaquette-transport difference multiplying an elementary skew
plaquette at the common endpoint. In particular
\[
 \|\mathcal N_\nu(x)\|\le C\,\Big[\max_{p\subset\mathcal P(x,\nu)}
                                  \|I-U_p\|\Big]^2
\]
on the unrestricted compact space, with a finite stencil
\(\mathcal P\). No small-field chart or Taylor estimate is needed.
The exact expression is more useful than replacing it by a
scalar bound in a sign-sensitive pairing.

There is a further exact diagonal cancellation. The two paths of
\([T_\mu,T_\nu^\dagger]\) encircle the elementary plaquette at
\(x-\hat\nu\), and their common endpoint is \(y=x+\hat\mu-\hat\nu\).
That plaquette's own skew part transported to \(y\) is
\(T_\mu^\dagger f_{\mu\nu}(y)\), which its holonomy fixes.
The paths of \([T_\mu^\dagger,T_\nu^\dagger]\) end at
\(y=x-\hat\mu-\hat\nu\), directly at the base of the plaquette
they encircle, so their difference kills \(f_{\mu\nu}(y)\).
Consequently the same correction has the exact expression
\[
 \mathcal N_\nu=\frac18\sum_{\mu\ne\nu}
   \big([T_\mu,T_\nu^\dagger]+[T_\mu^\dagger,T_\nu^\dagger]\big)
                   (1-T_\mu^\dagger) f_{\mu\nu}.
 \tag{3a}
\]
In particular its pointwise estimate can keep a genuine covariant
difference as the second factor, rather than use a generic second
curvature:
\[
 \|\mathcal N_\nu(x)\|\le
 C\big(\max_{p\subset\mathcal P}\|I-U_p\|\big)
 \big(\max_{\mu,y\text{ in stencil}}
       \|(1-T_\mu^\dagger) f_{\mu\nu}(y)\|\big).
\]
This mechanism uses the actual same face in the contracted
transport and does not assume that distinct nearby face
holonomies commute.

Equation (3) is not an interacting suppression estimate: \(\mathcal R_\nu\) contains **covariant** spatial and temporal differences, the field may be rough, and \(\mathcal N_\nu\) still needs its signed same-history normalized marked norm. It states exactly which genuine compact-gauge force occurs in this divergence channel.

## Original signed force insertion and the bare mass response

At finite lattice cutoff use the original literal \(\exp(-S_g-S_f)\) with all Grassmann variables kept until after the identity. For a complete external coefficient \(\mathcal O^a\) at the link (including the transported gluino and any legal reader), Haar integration of a total derivative gives
\[
 \sum_a\langle G_\nu^a\mathcal O^a\rangle
  =\frac4\beta\sum_a
       \left(\langle (\mathscr D^aS_f)\mathcal O^a\rangle
                         -\langle \mathscr D^a\mathcal O^a\rangle\right).
 \tag{4}
\]
All original AP boundary signs, Grassmann order, and coincident contractions remain. \(S_f\) is even, so moving \(\mathscr D^aS_f\) before the original odd mark causes no Grassmann sign. No inverse Dirac or Pfaffian matrix is taken, and there is no positivity assumption for a fixed gauge history. The first term is the actual Wilson hopping color current, bilinear in the gluino, inserted in the original product; the second is the literal source contact. A reader depending on the varied link must retain its derivative. If only the pin is supported there and takes the incoming form \(\mathcal O= \operatorname{Ad}_{U_\nu(x)}\lambda(x+\hat\nu)\) at the link tail, the contracted derivative of this bare transport alone vanishes:
\(\sum_a(\operatorname{ad}_{t^a}\mathcal O)^a=0\).
The outgoing untransported pin has no gauge derivative. This does not drop contacts from other sources or from the subsequent coherent evaluation of the cubic gluino mark.

For the original bare Wilson mass variation the local link current \(\mathscr D^aS_f\) is mass-independent, since the mass is the gauge-independent on-site bilinear. For a mass-independent literal source, differentiating (4) therefore acts only on the normalized original expectation:
\(\partial_m\langle F\rangle=-\langle(\partial_m S_f) F\rangle_c\).
If further source conventions use explicit mass factors their derivatives must be kept. This gives an exact substitution of the joined divergence force part by a fermionic current contact plus source derivative and normalized scalar covariance, not a vanishing claim. The complete electric anticommutator, other original marks, and the signed interacting relative comparison at the Wronskian scale remain open.
