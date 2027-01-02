# The four translation generators from the same mixed contact

OpenAI Codex, 2027-01-01. E14, F08. Compare
[the stress limit §§1–2](../../research/overlap_adjoint_20261205/overlap_integrated_stress_generators_dec26.md).
Use [tensor](tensor.md) with physical rows as in
[plateau](plateau.md), in the phase of sector §3.
We denote the axial vector by $R_\nu^{\rm ax}$ to
distinguish it from the cutoff radius.

## 1. The stress prescription

Take the symmetric representative of tensor §§2–3
with the fixed scalar subtraction of selection (5).
Concretely expand the single variation $\bar Q J$
of the normalized line (before the common $\sqrt2$
factor) on local fields through weight four by
onecontact, project the spinor indices with
$\overline{t^\nu_{\alpha a}}/2$, then remove the
two improvements $C^1/2+C^3/4$. In equations
\[
 C^1_{\mu\nu}=\partial_\nu R_\mu^{\rm ax}
                -\delta_{\mu\nu}\partial\cdot R^{\rm ax},\qquad
 C^3_{\mu\nu}=\varepsilon_{\mu\nu ij}\partial_i R_j^{\rm ax}.
\]
Use the scale of the axial vector in tensor (2),
where $\epsilon_{1234}=1$. Both improvements have
identically vanishing first divergence. The mirror
has opposite $C^1$ coefficient. The same symmetric
tensor results by tensor (1),(4), with the same
ordered scalar limits. Its integrated translation
on a complete list is (4) of nested. In using the
symmetric representative in a completed list take
the actual symmetric projection on both indices.
A change by a centered null before symmetrizing
uses the incident coefficient of contacts (1).
All these choices have fixed coefficients on the
lattice labels of extension at a fixed reference.
In particular they supply a physical operator with
the extraction, derivative and translated scalar
terms on every list as in normalization §3, with
top four in place of $7/2$.

In the unseparated formula the normal derivatives
of the divergence test retained in nested §2 are
part of the translation contact. For example the
identity for a smooth compact scalar $f$ is obtained
by using the centered null
$n_\nu(f)=\sum_\mu\Theta_{\mu\nu}(\partial_\mu f)$
of top five in contacts (1). A single incident set
$A$ then has coefficients of total normal order plus
output weight at most $w_A+1$, including normal
derivatives at the root, with its ordinary shuffle
sign. On any open plateau around the list the order
zero in that root gives precisely the negative sum
of test derivatives by nested (4). A curl paired
as an actual distribution with a gradient vanishes
by commuting derivatives. For independent derivative
labels the difference from this prescription is a
null and must be reduced also on the diagonal. The
conjugation in covariant §2 simply changes these
coefficient rules by the same partition maps.
This describes the local polynomial Ward identity.
Separate microscopic link incidences require their
own comparison before the continuum projection.

The number in the mixed action is zero by selection
(5), following the sign and periodic comparison for
the actual energy density. This fixes the additive
identity in the definition. In particular this is
not a choice of the spectral origin in reconstruction.
The operator identity in the full space transfers
by phase §1. In the selected component the vacuum
value remains zero: the current bracket is zero
between vacua by the annihilation and adjoint
identities of phase §1, and both improvements have
zero vacuum value by translation invariance.
The invertible spinor projection gives the claim
for every component of the tensor.

## 2. Recovering the generators

For $h_R$ of filter §3 use both localized chiralities
with the same function. By the single actions of
locality (3) in physical units one has on the
smooth domain
\[
 \begin{split}
 B_{\alpha a,R}&=\{\overline{\mathcal Q}_a,X_\alpha(R)\}
                      +\{\mathcal Q_\alpha,\bar X_a(R)\}\\
         &=4\sum_\nu t^\nu_{\alpha a}
                  (\Theta_{4\nu}+ C^3_{4\nu}/4)(h_R).              \tag{1}
 \end{split}
\]
Each contact carries a factor two from the two
physical rows. The cancellation of $C^1$ takes
place before either limit. The same formula holds
with both outer charges localized at a second
radius whose plateau contains the entire inner
support with margin as in plateau (3).

For each local vector $\psi$, filter (5) and
domains (1) imply in every graph order $l$
\[
 B_{\alpha a,R}\psi\longrightarrow
     2\{\mathcal Q_\alpha,\overline{\mathcal Q}_a\}\psi
     =-4(t^4_{\alpha a}H+i t^j_{\alpha a}P_j)\psi .                 \tag{2}
\]
Here $j=1,2,3$ is summed. In passing a global row
on the left of the error use one higher order, and
on the right use the invariant local span. The last
equality uses the enclosed stress action of nested
(4)–(5) in fullcone (1), transferred through phase.
It uses $p_4=-H$, $p_j=-iP_j$ from the positive time
and spatial translations on the original Euclidean
space. It has no hypothesis about the limit of the
time-smeared tensor.

Now $C^3_{44}=0$ and all nonzero terms of $C^3_{4j}$
are spatial derivatives. For any such term use
$-R_k^{\rm ax}(\eta_R\otimes\partial_i\chi_R)$.
It commutes with any fixed local word at sufficiently
large $R$. Applied to the vacuum its norm at graph
order $l$ is at most $C_l R^3(d^2+R^{-2q})$ by
the even part of filter (1) with the additional
derivative. Any zero-frequency atom is killed.
Move the fixed local word through and use its graph
bound. Thus the full curl term tends to zero on
the local span. Since
$\sum_{\alpha a}\overline{t^\mu_{\alpha a}}t^\nu_{\alpha a}
=2\delta_{\mu\nu}$, projecting (1)–(2) gives
\[
       \Theta_{44}(h_R)\longrightarrow -H,\qquad
       \Theta_{4j}(h_R)\longrightarrow -iP_j                       \tag{3}
\]
there in all graph orders. This identifies their
closures on this core with the physical generators
in Euclidean coordinates. For $P_j$ approximate
a vector in its maximal domain by its heat translates,
then approximate those in the energy graph using
phase §2 and $|P_j|\le H$.

Conversely substituting (3) into (1) and taking the
adjoint combination $-S$ identifies the physical
mixed bracket as
\[
 \{\mathcal Q_\alpha,\mathcal Q_\beta^*\}
   =2\left(
       \begin{array}{cc}
          H+P_3&P_1-iP_2\\
          P_1+iP_2&H-P_3
       \end{array}\right)_{\alpha\beta}.                           \tag{4}
\]
Indeed $t^4S^t=1,\ i t^j S^t=\sigma_j$ in this frame.
The signs and all projections are checked in
[filter.py](../checks/filter.py). This is the coefficient
fixed by the two physical current contacts and the
single stress action. The derivation uses the complete
quotient, not tests of the vacuum alone. A scalar
addition to $\Theta_{44}$ would also add
$R^3\int\chi$ times that number to (3), impossible
for the positive plateau in plateau §1. The ordered
contact exhaustion of nested §3 leaves no further
term. Gauge variations act trivially on singlet
inputs as detailed in the equal-chirality argument.
The identities extend to $D(H)$ for the two-row
products by domains §2. No extension of the cutoff
estimates to arbitrary vectors of that space is
used.
