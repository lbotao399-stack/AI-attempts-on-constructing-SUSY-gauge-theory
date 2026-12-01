# November current calibration and the original Majorana contact identity

1 December 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/signed_estimate`. Task 149, Wilson–Majorana
route, unchanged B08 acceptance. Original research input:
`921a1441fc3c99e454e96e083ce8881ceb7313ac`.

**Proved here:** the finite trace-zero contact argument transfers to the
complete original adjoint Majorana integral and gives (6), with its
Wilson remainder and both complete current-source contacts. The actual
QCD meson calibration preserves even fermion parity, so identifying one
of those meson labels with the original odd supercurrent through a
parity-preserving map is impossible unless that current is zero.
This restricted obstruction does not exclude estimates for even products
of odd sources, or an adaptation of the full QCD methods. No original
critical mass or small-residual sequence is obtained.

## 1. What is actually imported from November

The formal QCD source is pinned at
`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`; its normalization review is
pinned at `9b2971888b9d525431bdb398ae2cb3ac33bf28e5`.
[source_registry.json](source_registry.json) records the original paths,
Git blobs, SHA-256 hashes and byte counts. Full external sources are not
redistributed in this packet.

The following clauses have different roles and must remain distinct.

| Exact source | Content used here |
|---|---|
| `Massive/Target/Calibration.lean`, `SectionLaws.mesons`, `Transported`, `Mixing`, `System` | A common local bilinear section is mixed, averaged, transported, and matched to specified marked/unmarked Taylor coefficients at its reference scale. Its parity is preserved. |
| `Massive/Target/Euclidean.lean`, `Fields.System.parity` | The continuum field map preserves that same fermion parity. |
| `Massive/Target/Physics.lean`, `MassFields`, `Signals.Pair.trueA`, `trueV` | The unrescaled axial and vector divergence identities are part of the physical field statement. |
| `Affina/Pearls.lean`, `backs`, `destiny` | The proof establishes those pre-fit identities, then obtains the final density-rescaled identities. |
| `Massive/PCAC/Bare.lean`, `axialWard`; `PCAC/Bead.lean`, `near_trace` | The finite Wilson action identity retains its complete axial remainder. The off-diagonal flavor mark has zero trace. |
| Review `checks/MassCurrentProof.lean`, `mark_contact`, `finite_axial_contact` | Berezin integration transfers the mark to an arbitrary spectator, including overlapping insertions. No separated-support assumption removes its contact. |

In the source's notation, the pre-fit equations are

\[
\partial\!\cdot A_{ij}=b_{ij}P_{ij},\qquad
\partial\!\cdot V_{ij}=c_{ij}S_{ij}.
\tag{1}
\]

They are not obtained by defining the fitted masses. The later
definitions multiply the densities by
\(b_{ij}/(m_i+m_j)\) and \(c_{ij}/(m_i-m_j)\), with their proved
nonzero denominators. These definitions do not identify an original
Majorana source or its physical mass quotient. The common jet
calibration is itself a restriction; this note does not assume an
arbitrary rescaling preserves it. The review's remaining question is
whether the calibrated continuum currents carry the prescribed flavor
contact response through blocking and the limit. It is not an assertion
that the submitted finite contact or pre-fit identities are absent.

## 2. Transfer the finite argument to the original measure

Keep the full original Wilson operator, all four spinor positions,
all three adjoint colors, all lattice sites, and the original temporal
spin structure:

\[
\begin{aligned}
D_W(m)&=m+4-\frac12\sum_{\mu=0}^3
 [(1-\gamma_\mu)T_\mu+(1+\gamma_\mu)T_\mu^\dagger],\\
S_f&=\frac12\lambda^T C D_W(m)\lambda,
\qquad d_C\lambda=\frac{d\lambda}{\operatorname{Pf}(C)}.
\end{aligned}
\tag{2}
\]

The November chirality matrix is represented in the original gamma
convention by
\(\gamma_5=\gamma_0\gamma_1\gamma_2\gamma_3\). It acts on every
original spinor and does not discard either chirality. The exact
Clifford identities are

\[
\gamma_5^2=1,\qquad \operatorname{tr}_{\rm spin}\gamma_5=0,
\qquad \gamma_5^TC=C\gamma_5,
\qquad \gamma_5\gamma_\mu=-\gamma_\mu\gamma_5.
\tag{3}
\]

Consider the infinitesimal linear change of all the original gluinos
\(\delta\lambda=\gamma_5\lambda\), with the gauge links fixed.
Here \(\delta\) denotes this variation, not the physical response
determinant. The original Wilson Laplacian is
\(W=\sum_\mu[1-(T_\mu+T_\mu^\dagger)/2]\). It commutes with
\(\gamma_5\), including every antiperiodic seam sign. Directly from
(2), without an equation of motion,

\[
\begin{aligned}
\delta S_f
&=\frac12\lambda^T
 [\gamma_5^TC D_W+C D_W\gamma_5]\lambda\\
&=\frac12\lambda^TC\{\gamma_5,D_W\}\lambda
 =\lambda^TC\gamma_5(m+W)\lambda.
\end{aligned}
\tag{4}
\]

Thus the Majorana factor \(1/2\) has been retained. In the displayed
unnormalized bilinear convention its mass term has coefficient \(m\).
Replacing the original measure by a Dirac determinant, or copying a
two-flavor mass-sum coefficient without this calculation, would change
the identity.

For any polynomial in all the original Grassmann variables, the top
Berezin coefficient of its variation is its top coefficient times
the trace of the linear variation. That trace is
\(3N^4\operatorname{tr}_{\rm spin}\gamma_5=0\). Apply this exact
statement to \(e^{-S_f}O\), for an arbitrary ordered spectator \(O\).
The fermionic exponential is its entire finite polynomial. The even
derivation has the ordinary product rule, and hence

\[
\boxed{
\int d_C\lambda\,e^{-S_f}
 \lambda^TC\gamma_5(m+W)\lambda\,O
=\int d_C\lambda\,e^{-S_f}\,\delta O .}
\tag{5}
\]

This holds at every compact gauge field and real mass, including every
singular Dirac chart. It requires no inverse, Pfaffian division, mass
gap or positive gauge-fermion density. Multiplication by the unchanged
Wilson gauge weight and complete Haar integration preserve it. Dividing
by the original partition is legitimate wherever that partition is
nonzero; no link-dependent normalization is inserted.

This is the finite part of the November proof that transfers directly:
trace-zero integration by parts with the full action and arbitrary
spectators. The zero trace removes the measure-divergence term only.
It does not remove the Wilson insertion in (4).

The same argument is local. Let \(\delta_x\lambda_y\) be
\(\gamma_5\lambda_y\) when \(y=x\), and zero otherwise. The
antisymmetry of the complete matrix \(CD_W\) combines its two
quadratic variations exactly, giving

\[
\delta_xS_f=\lambda_x^TC\gamma_5(D_W\lambda)_x,
\qquad
\boxed{\int d_C\lambda\,e^{-S_f}
 \lambda_x^TC\gamma_5(D_W\lambda)_x\,O
=\int d_C\lambda\,e^{-S_f}\delta_xO.}
\tag{5a}
\]

Every hop from \(x\) to another site remains in \((D_W\lambda)_x\).
The trace of this local variation is already zero on its complete
twelve local coordinates. For the two original sources at \(y,z\),
the exact right side is the integral of

\[
\mathbf1[x=y](\gamma_5\chi(y))_a\chi_b(z)
+\mathbf1[x=z]\chi_a(y)(\gamma_5\chi(z))_b.
\tag{5b}
\]

Thus no separation assumption deletes a prescribed overlapping contact.
Summing (5a) over all original sites gives (5); the naive-derivative
part cancels by the complete Clifford and transpose identities, while
the Wilson part remains.

## 3. Both contacts of the actual full current

The original curvature source is
\(\chi_a(x)=\sum_j[\gamma(F^j(x))\lambda^j(x)]_a\), with all six
clover planes and all four leaves in each plane. Every curvature
Clifford matrix commutes with \(\gamma_5\). Therefore the complete
source, including the original sink spatial sum, obeys
\(\delta\chi_t=\gamma_5\chi_t\) and
\(\delta\chi(0)=\gamma_5\chi(0)\).

Write \(\widehat{\mathcal G}^{\chi}_{ab}\) for the original
unnormalized conditional source coefficient
\(\int d_C\lambda\,e^{-S_f}\chi_{t,a}\chi_b(0)\), as in the
companion signed-contact note. Equation (5) gives the full matrix
identity

\[
\boxed{\begin{aligned}
&\int d_C\lambda\,e^{-S_f}
 \lambda^TC\gamma_5(m+W)\lambda\,
                 \chi_t\chi(0)^T\\
&\qquad=\gamma_5\widehat{\mathcal G}^{\chi}
                +\widehat{\mathcal G}^{\chi}\gamma_5^T.
\end{aligned}}
\tag{6}
\]

Its left side contains the full four-gluino action insertion. Its right
side differentiates both complete source rows. No full-spinor trace has
been replaced by a single output. For the other two original temporal
sources, their complete Clifford factors give

\[
\delta S_0=-\gamma_5S_0,\qquad
\delta T_0=-\gamma_5T_0.
\tag{6a}
\]

The spatial sums and centered time differences commute with this
variation. Therefore, for each of the original source matrices
\(\widehat{\mathcal G}^{\partial_0^cS_0}\) and
\(\widehat{\mathcal G}^{\partial_0^cT_0}\), the right side of (6)
is respectively

\[
-\gamma_5\widehat{\mathcal G}^{\partial_0^cS_0}
 +\widehat{\mathcal G}^{\partial_0^cS_0}\gamma_5^T,
\qquad
-\gamma_5\widehat{\mathcal G}^{\partial_0^cT_0}
 +\widehat{\mathcal G}^{\partial_0^cT_0}\gamma_5^T.
\tag{6b}
\]

The left sides retain the same complete action insertion and the
corresponding original source/probe pair. In particular setting the
bare mass to zero in (6) leaves

\[
\int d_C\lambda\,e^{-S_f(0)}
 \lambda^TC\gamma_5W\lambda\,\chi_t\chi(0)^T
=\gamma_5\widehat{\mathcal G}^{\chi}(0)
  +\widehat{\mathcal G}^{\chi}(0)\gamma_5^T.
\tag{7}
\]

Equation (7) supplies no vanishing of that Wilson term. This is an
exact identity in the full interacting regulator, not a small-field
or zero-coupling replacement. The Wilson insertion is also the place
where the finite axial calculation must be distinguished from a
continuum anomaly argument; no continuum anomaly conclusion is inferred
from its finite trace-zero measure variation.

For the original two-history numerator and determinant, apply (5)
to one history at a time. A four-gluino contact in that history multiplies
the complete two-gluino coefficient in the other history. Equivalently
one may sum the two separate variations, retaining both results. No
common gauge field or single Grassmann integral replaces the two
independent histories.

## 4. Why this does not identify the SUSY mass readout

Fermion parity changes the sign of each fermion while leaving the gauge
field fixed. Each actual QCD meson seed in
`Calibration.SectionLaws.mesons` contains a barred and an unbarred
field, so it is even. `RawSym.parityActs`, `SectionLaws.parity`,
`Mixing.parity`, and `Fields.System.parity` carry that exact parity
through the specified lattice section, mixing and continuum field map.
Linear averaging and a scalar density renormalization also preserve it.
Thus all four individual PCAC labels in (1) are even.

The original fields \(\chi,S_\mu,T_\mu\) contain one gluino and are
odd. Suppose a linear source comparison preserved parity and identified
an individual even PCAC label with one of those original currents. Its
image would simultaneously be even and odd. Over the original complex
coefficient field this gives

\[
\chi=-\chi\quad\Longrightarrow\quad 2\chi=0
\quad\Longrightarrow\quad\chi=0,
\tag{8}
\]

and the same conclusion holds for the proposed current image. The
original clover source is a nonzero polynomial with four spinor outputs.
For example, take the actual constant compact links
\(U_0=U_3=I\), \(U_1=(I+2T_1)/\sqrt2\),
\(U_2=(I+2T_2)/\sqrt2\). The complete four-leaf clover gives
\(F_{12}=T_3\), with its other five planes zero, so the full source
is \(\chi_a=(\gamma_1\gamma_2\lambda^3)_a\), with four
independent outputs. Every original fermion variable remains present.
This witness establishes a nonzero polynomial, not a nonzero integrated
amplitude. Consequently the particular identification above cannot be
the transfer.

The scope of (8) is deliberately narrow. The QCD source hierarchy
contains odd baryons: `Physics.Content.odd` explicitly requires a
nonzero odd field. Equation (8) is not an even-only claim about that
hierarchy. Nor does it exclude estimates for the even product
\(\chi_a\chi_b\), which is precisely the spectator in (6). Such an
estimate needs its own actual gauge-representation and source dictionary,
Majorana measure comparison, and physical normalization. Those are not
provided by identifying an individual meson current with \(S_\mu\).

There is also a direct operator distinction. The variation used in
(4) fixes every gauge link and preserves the number parity of a
spectator. The original supersymmetry variation changes links by a
gluino expression and changes the gluino by curvature. Its Ward identity
therefore retains the original gauge force and cubic Pfaffian contacts.
The finite axial contact theorem has not identified these two
variations. It proves (6), not a cancellation of the last two signed
inside-clover terms in the original numerator.

The original condition is still, in its unchanged normalization,

\[
\mathfrak m_N=
\frac{\widehat s_2\widehat\tau_1-
      \widehat s_1\widehat\tau_2}
     {\widehat c_1\widehat\tau_2-
      \widehat c_2\widehat\tau_1}
=\frac{P_N}{\widehat\delta_N},\qquad
\widehat\delta_N\ne0,\qquad
N\mathfrak m_N\longrightarrow0.
\tag{9}
\]

Neither (1) nor (6) supplies the required denominator control or a
bound for (9) on the same original capped mass sequence. The coupling,
cutoffs, mass cap, full sources and independent histories remain those
of B08. No completion credit is assigned.

## 5. Exact verification and its limits

`verify_complete_majorana_axial_contacts.py` has one primary group.
It checks the trace identity on all 4,096 monomials of the complete
twelve-generator local adjoint Majorana algebra and the even Leibniz
rule on all 49,152 generator/monomial pairs. These local basis identities
apply with arbitrary remaining-site spectators; they do not integrate
out or delete any physical site. The proof above uses them for the
entire original finite exponential and all its contacts. The program
does not materialize the full \(12N^4\)-coordinate matrix: the
cross-site sewing in (5a) is the dimension-independent analytic
calculation above, distinct from the executed local basis check.

The same group checks the full four-spinor Clifford identities, all
three colors, arbitrary full color matrices in every oriented Wilson
direction, and every curvature plane in the source identity. The
original charge-matrix Pfaffian normalization is retained. It verifies
the coefficient \(1/2\) in the complete quadratic variation and both
source contacts as Grassmann polynomials for each of the original
\(\chi,S_0,T_0\) source families. It also checks that the even
PCAC seeds and odd original current have the parities used in (8).

External source bytes are verified by the aggregate gate against the
immutable pinned checkouts. This component does not replay the Lean
construction, compute a physical Haar integral, or prove a continuum
current matching theorem. The finite transfer (5)--(6), and the precisely
limited source-identification obstruction (8), are its entire claims.
