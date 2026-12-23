# Gauge action saved by changing a bounded density of links

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap E10.1 and E07 at C14, C18
and D02. Li Botao, operator. OpenAI Codex GPT-6 /root, author.
23 December 2026 UTC. Output [adjoint overlap research](./).
Input main **05e0ea933fdbf57dca8b62933b275b2d36c6de80**,
map 1.8.0, ledger **fd12a3c91c1574673a86d51a9e9b96839f2896dc**.
All local inputs outside this packet refer to that revision.

## 1. The missing local estimate

The [unrestricted tail (1)](overlap_unrestricted_collar_dec20.md)
gives inverse margin powers below $7/6$. The
[angular integral (1)](overlap_collar_rotations_dec20.md) gives an
inverse cube in the second log derivative. The
[absolute estimate](overlap_real_force_dec20.md) retains a selection of
faces or a cutoff. The [signed estimate](overlap_signed_force_dec21.md)
pairs the most singular part with a differentiated Majorana coefficient.
[E10.1](../../milestones/physical_suppliers_1_8.md) requires the forces
and ordered action derivative before this combination.

Keep the [original product](gauge_weight.md), positive fundamental
links on the four-torus of side $N=32\cdot3^i$, and each positive
elementary face $f$ once. Write $U_f$ for its ordered holonomy,
$E_f=1-\operatorname{Tr}(U_f)/2$ for its deficit,
$\alpha=4\arcsin(1/480)$ for the angular support radius,
$s_*=1-\cos\alpha$ and $s_f=s_*-E_f$ for the two cosine margins.
Working on the open support means $s_f>0$ on every face.
Take $\beta=4/g^2$ with $\beta/\log N$ in a compact positive interval.
Use product probability Haar times the original gauge weight for
$d\mu_\beta$. A constant per face cancels between numerator and
denominator. No restriction on connected components is imposed.

The first question is deterministic. Given a face of fixed positive
deficit, can one lower the sum of deficits by a fixed amount per
resampled link, leave every other link fixed and put **all** incident
faces strictly inside a smaller cap? The set of links may have to grow
on fields containing arbitrarily long clusters. Its position and shape
must still be summable at the indicated face. No uniform bound on the
conditional law of one link with arbitrary fixed staples is assumed.
The [junction example §4](overlap_collar_pieces_dec20.md) has multiplicity
six on every link and survives every previously specified deletion round.

## 2. Fermion cost of changing such a set

Use the full [Majorana integral §§1–3](measure_and_chiral.md), including
the positive exponent $\lambda^T C D_m\lambda/2$ with charge $C$, periodic
spatial spin and antiperiodic time spin. In
[November Lemmas Safe.polar_square, Safe.polar_star and WilsonFrame.overlap,
lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64),
blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**, the sign of the
Hermitian Wilson kernel $H$ is a self-adjoint involution. With
$\Gamma$ the spin grading, the original operators and vacuum law are
$$
 D=\tfrac12(1+\Gamma\,\mathrm{sign}(H)),\qquad
 D_m=m+(1-m)D,\qquad
 p_m=\operatorname{Pf}(CD_m)=|\det D_m|^{1/2},\qquad
 d\mathbb P_m=p_m\,d\mu_\beta/Z_m,\quad Z_m=\int p_m\,d\mu_\beta .
$$
Here $0\le m\le1$ is the **bare** mass. The
[WilsonFrame.gap calculation, lines 128–216](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L128-L216),
blob **db71bd3e8cf38dc64154e75552717e434acbc64d**, bounds six
cross terms from below by $-5/60$ each. Indeed the adjoint
plaquette chord is at most twice the fundamental chord, hence at
most $1/60$, and the spin seam is flat. Thus $H^2\ge1/2$ and
$\|H\|\le13$ on both admitted endpoints. There need not be an
admitted interpolation between endpoints. Unitarity of $2D-1$ gives
$D_m^\dagger D_m=m^2+(1-m^2)D^\dagger D$.

Test the resulting replacement in this very law, first at positive
mass, retaining its price as the mass decreases. Separate any use of
a mass bound from what holds at the massless vacuum or for unsaturated
and saturated sources. Require distinct technical and scope review.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
