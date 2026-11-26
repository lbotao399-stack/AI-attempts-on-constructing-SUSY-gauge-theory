# The full repeated-free terminal Pfaffian: a quantitative normalization mechanism

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, source subagent
`/root/quartic`. Task and immutable input: `work_packet.md`.
24 November 2026. Separately audited in [the mass-agent review](../mass/terminal_reference_normalization_review.md); the parent agent also checked the complete calculation.

This note proves a finite physical terminal-volume theorem. The fermion
matrix is the actual repeated free family with its complete covariant path
extension. The curvature stabilizer and its opposite quadratic term cancel
exactly before the theorem is applied. The theorem does not replace that
matrix by an ordinary Wilson matrix.

The scalar hypothesis is a uniform two-sided comparison with the Wilson
plaquette action. Section 8 verifies it for the existing complete positive
reference family. The proof establishes that reference's normalizer; a
normalizer bound is not one of its assumptions. Matching the complete
accumulated physical output to that reference remains a separate task.

## 1. Physical terminal data

Fix a finite four-dimensional terminal torus, with integer periods
\(N_0,N_1,N_2,N_3\), \(V=N_0N_1N_2N_3\), and
\(L=\max_\mu N_\mu\). Gauge links are periodic; fermions are antiperiodic
in direction zero and periodic in the other directions. All links are
integrated over SU(2), with normalized Haar measure.

The original Wilson normalization is
\[
S_W(U)=2\sum_p[2-\operatorname{Tr}_{\mathbf2}U_p]
      =2\sum_p\|I-U_p\|_{\rm op}^{\,2}.                         \tag{1}
\]
The scalar action \(S_j\) is gauge invariant and real. Assume, for two fixed
positive numbers \(c_{\rm gauge}\le C_{\rm gauge}\), independent of the
free-family depth \(j\),
\[
c_{\rm gauge}S_W(U)\le S_j(U)\le C_{\rm gauge}S_W(U)
                   \quad\hbox{on every compact field}.          \tag{2}
\]
It is this entire action, including any exact scalar reference changes,
that must obey (2).

Use the exact repeated free matrices and full path extension in
[free_blocked_fermion_family.md](../../stage35_20261124/sources/free_blocked_fermion_family.md)
and
[curved_fermion_reference.md](../../stage35_followup_20261124/gauge/curved_fermion_reference.md).
In particular \(b=3^j\), every alias and every winding are retained,
and
\[
\|D_j(r)\|\le4e^{-\sigma|r|_1},\qquad
\sigma=(2^{21}\pi^2)^{-1}.                                    \tag{3}
\]
For \(b\ge3\), on the complete real momentum torus,
\[
\operatorname{Re}D_b(p)\ge\frac{4|p|^2}{27\pi^2}I,\qquad
\|D_b(p)\|\le3.                                               \tag{4}
\]
The initial Wilson member satisfies the lower bound in (4); its norm is at most eight, which is included in the common bound M below.
Let \(D_j^{\rm cov}(U)+mI\) be the physical terminal quadratic matrix and
require
\[
|m|\le\frac1{54N_0^2}.                                        \tag{5}
\]
This is a terminal mass condition, not a claim about the unknown
interacting bare trajectory.

Use the exact lattice sums \(S_0,S_1\) from the cited curved-reference
proof. The following deliberately conservative quantities are uniform
in \(j\):
\[
\begin{gathered}
M=9+4S_0(e^{-\sigma}),\qquad n=6V,\qquad d=9V+3,\\
a=\frac{2c_{\rm gauge}}{(27V+6)L^4},\qquad
B=60C_{\rm gauge}V,\\
t=\min\left\{\frac14,\frac2\pi\sqrt{\frac aB}\right\},\qquad
s=\frac2\pi\sqrt{\frac a{2B}},\qquad
p_{\rm flat}=(54N_0^2)^{-n},\\
H_{\rm Pf}=24nM^{n-1}S_1(e^{-\sigma})+16M^n,\\
g_*=\sqrt{2ea}
       \left[\frac{p_{\rm flat}(ts)^d}{2H_{\rm Pf}}\right]^2 .
\end{gathered}                                                \tag{6}
\]
Here \(e\) is the base of the exponential. These are finite, explicitly
positive constants at the fixed terminal torus.

For every \(0<g\le g_*\), the full signed quadratic reference satisfies
\[
\boxed{\quad
\frac{\displaystyle\int e^{-S_j(U)/g^2}
       \frac{\operatorname{Pf}[C(D_j^{\rm cov}(U)+m)]}
            {\operatorname{Pf}C}\,dU}
     {\displaystyle\int e^{-S_j(U)/g^2}\,dU}
\ \ge\ \frac12p_{\rm flat}t^d>0 .
\quad}                                                       \tag{7}
\]
All physical zero holonomies, singular Majorana fibers and rough fields
remain in the integral in (7).

## 2. Exact independent Haar coordinates

Choose the coordinate-order tree from the origin: the path to \(x\)
first moves in direction zero, then one, then two, then three. Fix this
tree by a gauge change. Gauge invariance and normalized Haar give an
exact integral over \(4V-(V-1)=3V+1\) independent remaining links.
No gauge orbit or topological sector is omitted.

Among those links choose the four root-axis closing links. Denote their
values by \(h_\mu\). Given these four values, put \(H_e=I\) on every
nonseam edge and \(H_e=h_\mu\) on an edge crossing the \(\mu\)-seam.
Write the other \(3V-3\) independent links as \(U_e=r_eH_e\).
On tree and chosen root closing links \(r_e=I\).
This is a Haar-preserving triangular change of variables. Define, only
for this proof, its nonnegative comparison energy
\[
E(r,h)=\sum_{e\ {\rm residual}}\|I-r_e\|_{\rm op}^2
 +\sum_{\mu<\nu}\|h_\mu h_\nu-h_\nu h_\mu\|_{\rm op}^2 .         \tag{8}
\]

A nonseam residual is a based contractible loop filled by at most
\(3(L-1)\) plaquettes. For a seam edge, translate its winding loop to
the root axis: the three strips have total area at most
\(N_\mu\sum_{\nu\ne\mu}x_\nu\le3L^2\).
The commutator of two root winding loops is filled on the periodic
cover by a rectangle of at most \(L^2\) plaquettes.
Exact non-Abelian telescoping expresses each difference as a sum of
unitary conjugates of these plaquette differences. Cauchy--Schwarz,
with all repeated cover occurrences counted, therefore gives
\[
E\le(27V+6)L^4\sum_p\|I-U_p\|_{\rm op}^2 .                     \tag{9}
\]

Conversely, replace the four edges of a plaquette by their \(H_e\).
Its error is at most the sum of the four residual chords. The resulting
plaquette is the identity unless two seams meet; at their intersection
it is the corresponding commutator of \(h_\mu,h_\nu\).
The squared sum of these at most five terms is at most five times the
sum of their squares. Each residual edge has six plaquette incidences,
with multiplicity on small periodic quotients. A fixed holonomy
commutator occurs at most \(V\) times. Thus
\[
\sum_p\|I-U_p\|_{\rm op}^2
 \le30\sum_e\|I-r_e\|_{\rm op}^2
      +5V\sum_{\mu<\nu}\|[h_\mu,h_\nu]-I\|_{\rm op}^2
 \le30VE .                                                     \tag{10}
\]
Equations (1), (2), (9), (10) imply the pointwise comparison
\[
aE\le S_j\le BE.                                              \tag{11}
\]

## 3. A positive holonomy probability and an exact moment bound

Write a residual link as
\(\exp(i\theta\,{\bf n}\cdot\sigma)\), \(0\le\theta\le\pi\).
For a holonomy first factor its nearest center, so its remaining angle
lies in \(0\le\theta\le\pi/2\). In both cases contract the remaining angle
to \(u\theta\), where \(0<u\le2/\pi\). The two nearest-center
hemispheres have disjoint images, up to measure-zero boundaries.
On every SU(2) factor the Haar Jacobian is
\[
u\left[\frac{\sin(u\theta)}{\sin\theta}\right]^2\ge u^3.         \tag{12}
\]
The inequality follows from concavity of sine on \([0,\pi]\).

For a residual chord,
\(\sin(u\theta/2)\le(\pi u/2)\sin(\theta/2)\).
For the imaginary quaternion vector of a center-factored holonomy,
\(\sin(u\theta)\le(\pi u/2)\sin\theta\).
Since
\[
\|h_\mu h_\nu-h_\nu h_\mu\|_{\rm op}
       =2|{\bf b}_\mu\times{\bf b}_\nu|,                       \tag{13}
\]
where \({\bf b}_\mu\) is its imaginary quaternion vector, the
commutator square contracts by at most \((\pi u/2)^4\).
The residual square contracts by at most \((\pi u/2)^2\).
Consequently
\[
E({\rm contracted\ field})\le\frac{\pi^2u^2}{4}E,\qquad
dU_{\rm contracted}\ge u^d\,dU.                              \tag{14}
\]
The comparison energy is used only for these bounds. It never replaces
the physical scalar weight.

For \(u=t\) in (6), every contracted temporal holonomy is within angle
\(\pi/8\) of a center. Moreover
\(BE({\rm contracted})\le aE\).
Equations (11)--(14) prove, under the normalized actual scalar law,
\[
\Pr_{S_j}\{h_0\hbox{ is within angle }\pi/8
                         \hbox{ of either center}\}\ge t^d.   \tag{15}
\]
This lower bound is independent of \(g\) and \(j\).

To calculate a moment, let
\(Z_E(q)=\int e^{-qE}\,dU\). The same contraction with \(u=s\)
gives \(Z_E(B/g^2)\ge s^d Z_E(a/(2g^2))\). Also
\[
E^{1/4}e^{-aE/g^2}
\le\left(\frac{g^2}{2ea}\right)^{1/4}
                         e^{-aE/(2g^2)}.
\]
Using the numerator upper bound and denominator lower bound in (11),
\[
\boxed{\quad
\mathbb E_{S_j}E^{1/4}
\le s^{-d}\left(\frac{g^2}{2ea}\right)^{1/4}.
\quad}                                                       \tag{16}
\]
No conditional probability or extensive signed comparison occurs.

## 4. A nearby complete flat field

Put \(\delta=E^{1/4}\) during this paragraph. If \(\delta\le1/8\),
choose a holonomy whose imaginary quaternion vector has maximal length.
If that length is at most \(\delta\), replace all four holonomies by
their nearest centers; each changes by at most \(\sqrt2\delta\).
Otherwise use the axis of the maximizing vector. By (13), every other
imaginary vector has perpendicular part at most
\(\delta^2/(2\delta)=\delta/2\). Keep its real part and parallel
imaginary part, and normalize those retained quaternion entries to
unit length. This constructs four commuting SU(2) holonomies, each
within \(2\delta\) of the original. The procedure is a comparison
construction, not a restriction on the integrated fields.

The flat seam field with those holonomies differs from the tree-gauge
field on each fundamental link by at most
\[
\|I-r_e\|+2\delta\le\delta^2+2\delta\le3\delta.                 \tag{17}
\]
Adjoint links differ by at most \(6\delta\). Telescoping every full
covariant path in (3), including windings, gives
\[
\|D_j^{\rm cov}(U)-D_j^{\rm cov}(U_{\rm flat})\|
          \le24S_1(e^{-\sigma})\delta.                         \tag{18}
\]
The same estimate holds for row and column sums of spinor-color block
norms, so the operator bound follows from Schur's test. The mass cancels
in the difference.

If the original temporal holonomy is in the event in (15), its repaired
one is within angle \(\pi/4\) of a center. Indeed the SU(2) angular
distance is at most \((\pi/2)\) times its chord, hence at most
\(\pi\delta\le\pi/8\).
For \(\delta>1/8\), choose all comparison holonomies to be their
nearest centers instead. This remains a complete flat field; the
large-energy comparison below is bounded directly, without using (18).
The choice is measurable after fixing a deterministic tie convention.

## 5. The full flat Pfaffian and its uniform lower bound

For real momentum the exact alias covariance is a real scalar matrix
plus a purely imaginary real linear combination of the four gamma
matrices. Inversion preserves this form. Consequently every complete
four-spinor block of \(D_b(p)+mI\) has determinant
\[
\left[
  \left(m+\tfrac14\operatorname{Tr}_{\rm spin}D_b(p)\right)^2
 +\tfrac1{16}\operatorname{Tr}_{\rm spin}
       \bigl((D_b(p)-D_b(p)^\dagger)^\dagger
                    (D_b(p)-D_b(p)^\dagger)\bigr)
\right]^2 .                                                   \tag{19}
\]
The expression inside the square is nonnegative. Simultaneously
diagonalize the four commuting adjoint holonomies; all three color
characters and every thermal momentum remain. The product of the
brackets in (19), over all those momentum-color labels, is a polynomial
in \(m\). Its square is the complete determinant. The oriented Pfaffian
has the same square and the same positive leading coefficient at large
positive mass. The two polynomials are therefore identical.
This proves
\[
\frac{\operatorname{Pf}[C(D_j^{\rm cov}(U_{\rm flat})+m)]}
     {\operatorname{Pf}C}\ge0                                \tag{20}
\]
for every real mass and every flat holonomy, including its exact zeros.
This argument takes no inverse at a physical zero.

For a temporal holonomy within angle \(\pi/4\) of a center, all adjoint
phases have modulus at most \(\pi/2\). Antiperiodicity therefore gives
\(|p_0|\ge\pi/(2N_0)\) in every complete momentum-color block.
Equations (4), (5) give
\[
\operatorname{Re}[D_b(p)+mI]\ge(54N_0^2)^{-1}I .
\]
Every singular value has this lower bound. The full Pfaffian obeys
\[
\frac{\operatorname{Pf}[C(D_j^{\rm cov}(U_{\rm flat})+m)]}
     {\operatorname{Pf}C}\ge p_{\rm flat}.                    \tag{21}
\]
No color or momentum sector was dropped in deriving either (20) or (21).

## 6. Keeping the signed rough contribution

On every real compact field,
\(\|D_j^{\rm cov}+m\|\le M\).
For complete skew matrices of size \(2n\), the Pfaffian cofactor identity
and the bound on every complementary singular product imply
\[
|\operatorname{Pf}A-\operatorname{Pf}B|
\le nM^{n-1}\|A-B\|                                           \tag{22}
\]
whenever both norms are at most \(M\). One obtains the identity on
invertible matrices by differentiating the Pfaffian, and then extends
it through kernels polynomially. The factor \(n\) follows from
one half the nuclear norm of the complete cofactor matrix.
The unitary charge matrix does not change the operator norm.

For \(\delta\le1/8\), (18), (22) bound the signed difference from the
flat comparison by \(24nM^{n-1}S_1\delta\).
For \(\delta>1/8\), both full Pfaffians have modulus at most \(M^n\),
so their difference is at most \(2M^n\le16M^n\delta\).
Together with (20), (21), this yields the pointwise lower bound
\[
\frac{\operatorname{Pf}[C(D_j^{\rm cov}(U)+m)]}{\operatorname{Pf}C}
\ge p_{\rm flat}\,1_{\{h_0\ {\rm near\ a\ center}\}}
                       -H_{\rm Pf} E^{1/4}.                  \tag{23}
\]
The negative contribution from every rough or singular field remains
on the right-hand side. Integrating (23) and using (15), (16) proves
\[
\frac{Z_{\rm ref}}{Z_{\rm gauge}}
\ge p_{\rm flat}t^d
-H_{\rm Pf}s^{-d}\left(\frac{g^2}{2ea}\right)^{1/4}.
\]
The definition of \(g_*\) in (6) makes the second term at most one
half of the first, establishing (7).

## 7. What the normalization does and does not prove

The entire reference has been normalized uniformly in the free-family
depth at a fixed physical terminal lattice. The estimate retains its
opposing stabilizer, thermal spin structure, all holonomies and all
physical zero fibers. Its constants may grow with terminal volume.
It is not a thermodynamic-limit estimate.

To use (7) for C14/C15, one must still verify (2) for the complete scalar
reference of the actual output, bound its remaining complete interaction
and source dictionary in the terminal coefficient norm, and place the
actual mass trajectory in (5). A lower bound obtained only from the
bounded last gauge kernel, of the form \(\exp[-C V/g^2]\), cannot replace
(15) in this proof: it would not absorb the explicit \(g^{1/2}\) error
in (16). The comparison in (2), or a stronger same-measure replacement,
is the substantive scalar hypothesis.

## 8. Application to the existing full all-depth reference

The separate
[complete Wilson comparison](../compact/positive_reference_wilson_comparison.md)
proves, on every compact field and with every winding,
\[
cS_W\le S_j^+\le(c+M_{\rm gauge}^2+1)S_W,\qquad
c=\frac{(2/\pi)^{12}}{722},
\]
where the explicit, depth-independent row bound is
\[
M_{\rm gauge}=\sqrt{M_K+c}
 \left(\frac{1+e^{-\sigma_+}}{1-e^{-\sigma_+}}\right)^4 .
\]
Here \(M_K,\sigma_+\) are exactly the constants of
[positive_reference_localization.md](../../stage40_connected_20261124/compact/positive_reference_localization.md),
equations (1)--(2). They are not unknown physical output norms.
Thus set \(c_{\rm gauge}=c\) and
\(C_{\rm gauge}=c+M_{\rm gauge}^2+1\) in (6).
This discharges (2) for the existing full positive gauge reference.
The finite positive core is also covered, with \(c_{\rm gauge}=c/2\);
its full tail must then remain in the physical interaction.

For the fermions, use exactly
\[
D_j^+(U)-V(U)I+mI=D_j^{\rm cov}(U)+mI .
\]
The opposite stabilizer in this equality is retained before the
normalization proof. Its large global coefficient is not included in a
purported small perturbation. All fermion hypotheses (3)--(5) and all
gauge hypotheses of the reference theorem are therefore supplied by the
existing actual reference constructions. The remaining physical
output/reference difference, source transport and tuned-mass conditions
are not supplied by this application.
