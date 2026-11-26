# A quantitative backward mass graph for the complete exact map

24 November 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, mass/extraction agent. Task and immutable input:
[work_packet.md](work_packet.md).

This note solves the backward graph problem with explicit constants.
Its hypotheses concern the complete interacting map; they are listed
separately from the reference estimates already proved. In particular
the theorem does not infer an interacting critical trajectory from a
free mass formula or from a real-mass amplitude cap.

## 1. Complete coordinates and the exact free nonlinear part

Use the complete free mass chart of
[complete_mass_chart.md](complete_mass_chart.md), including its full
operator, scalar Pfaffian, retained quadratic and original-source
contacts. For one fixed grouped scale \(L=3^k\), its free mass map is
\[
 f_L(m)=\frac{Lm}{1+(L-1)m/2},\qquad
 f_L^{-1}(y)=\frac{y}{L-(L-1)y/2}.
 \tag{1}
\]
All other coefficients and the entire remainder of the exact density
are denoted by \(u\) in this theorem. This is a coordinate on a
complete coefficient Banach space, not a reduced field space.
Every physical gauge field, every Majorana coordinate, all five
other possible mass channels, all source contacts and higher fermion
degrees remain. Its norm must be the one actually used by the
admitted input theorem, including its separate compact envelope.

Suppose an exact step, expressed in these complete coordinates,
has the form
\[
                 m'=f_L(m)+\beta_j(m,u),\qquad
                 u'=\Phi_j(m,u).
 \tag{2}
\]
An extraction/reconstruction identity must verify (2) for the actual
map. The cover mass parameter is not silently identified with the
finite thermal shortest-lift mass test; its complete winding
correction must be included in \(\beta_j\) and \(u'\) as required
by that coordinate identity.

## 2. Explicit hypotheses on one common physical domain

Let \(|m|\le R\), where \(R\) is inside the grouped fine disk
of complete_mass_chart.md, (22), and inside the actual complete
lifted/source disk used by the interacting map. In particular require
\(R<2/(L-1)\), so \(f_L\) is defined on the whole interval.
Let \(\mathcal B\) be a closed ball for the complete interaction
coordinate. Assume the exact \(\Phi_j\) maps this whole product
domain into \(\mathcal B\). Uniformly in the admitted steps, require
\[
 \begin{gathered}
 |\beta_j|\le b_0,\qquad
 |\partial_m\beta_j|\le a_0,\qquad
 \operatorname{Lip}_u\beta_j\le b_1,\\
 \|\partial_m\Phi_j\|\le c_0,\qquad
 \operatorname{Lip}_u\Phi_j\le q.
 \end{gathered}
 \tag{3}
\]
The constants \(a_0,b_1,c_0,q\) have different meanings and must
not be identified. In particular \(b_1\) need not be small: the
complete twelve-coordinate calculation in
[complete_mass_response.md](complete_mass_response.md) gives the
exact quartic-to-mass coefficient \(-1210/729\). A small quartic
amplitude alone does not make its derivative with respect to that
quartic coefficient small.

Set, for this scalar inverse estimate,
\[
 z=R+b_0,
 \qquad
 \kappa=\frac{L}{[L-(L-1)z/2]^2}.
 \tag{4}
\]
Assume
\[
 z<\frac{2L}{L-1},\qquad
 b_0\le f_L(R)-R.
 \tag{5}
\]
The second inequality makes \(f_L^{-1}([-z,z])\subset[-R,R]\).
The first makes the exact derivative of \(f_L^{-1}\) bounded by
\(\kappa\) on that interval. Its denominators, not merely the
linear coefficient \(L\), are retained.

For the graph bound define
\[
 A=1-\kappa(a_0+q),\qquad
 H=\frac{2\kappa b_1}{A},
 \tag{6}
\]
and require
\[
        A>0,
       \qquad 4\kappa^2b_1c_0\le A^2.
 \tag{7}
\]
These are quantitative conditions, not a conclusion of C12 alone.

## 3. Solve each backward equation, keeping the full forward state

Suppose the next mass graph \(h_{j+1}:\mathcal B\to[-R,R]\)
has Lipschitz constant at most \(H\). For every \(u\in\mathcal B\)
solve the exact scalar equation
\[
 m=f_L^{-1}
       \left[h_{j+1}(\Phi_j(m,u))-\beta_j(m,u)\right].
 \tag{8}
\]
Equation (5) keeps its right side in \([-R,R]\). Its Lipschitz
constant in \(m\) is at most
\[
                  \vartheta=\kappa(a_0+c_0H).
 \tag{9}
\]
Equations (6)--(7) imply
\[
 \kappa c_0H\le A/2,
 \qquad
 \vartheta\le(1+\kappa a_0-\kappa q)/2<1.
 \tag{10}
\]
The contraction theorem therefore supplies one and only one solution
\(m=h_j(u)\) on this interval. Comparing (8) for two complete
interaction coordinates gives
\[
 \operatorname{Lip}h_j
       \le\frac{\kappa(Hq+b_1)}{1-\vartheta}\le H.
 \tag{11}
\]
For the last inequality calculate explicitly
\[
 H[1-\kappa(a_0+q)]-\kappa c_0H^2
       =2\kappa b_1-\kappa c_0H^2\ge\kappa b_1,
 \tag{12}
\]
where (7) was used. This proves preservation of the entire graph
class, including a possibly large interaction-to-mass derivative.

Given an admitted terminal graph \(h_N\), repeat this construction
backward. For any actual initial complete interaction \(u_0\), choose
\(m_0=h_0(u_0)\), and evolve the full \(\Phi_j\) forward. Equation
(8) guarantees \(m_j=h_j(u_j)\) at every step and the chosen terminal
condition. No interaction coefficient or source degree is discarded
in this forward evolution.

## 4. Dependence on the terminal condition and infinite depth

If two terminal graphs obey the same range and Lipschitz bounds,
their backward solutions obey
\[
 \|h_j-\widetilde h_j\|_\infty
 \le\frac{\kappa}{1-\vartheta}
                 \|h_{j+1}-\widetilde h_{j+1}\|_\infty.
 \tag{13}
\]
Thus the additional explicit condition
\[
                         \kappa<1-\vartheta
 \tag{14}
\]
gives a contraction of terminal data. If all domains and estimates
hold for arbitrary numbers of steps, terminal changes are bounded by
\(2R[\kappa/(1-\vartheta)]^{N-j}\). Comparing successive terminal
depths and summing this geometric bound gives a unique limiting
backward graph on the common domain. This conclusion requires the
actual common domain for all those steps; a finite list of verified
free matrices is insufficient.

## 5. Which hypotheses the new estimates can supply

The primitive theorem
[primitive_mass_derivative.md](primitive_mass_derivative.md) supplies
an actual full-output derivative bound on a proved complex-mass
domain. If a complete primitive variation has charge
\(\epsilon_{\rm mark}\), its mass-test derivative at the disk
center is at most
\[
                    \frac{16\sigma A_f}{u_0R}
                                     \epsilon_{\rm mark}.
 \tag{15}
\]
Its undifferentiated mass bound is the same expression without
\(R^{-1}\). The entire output derivative, before the mass test,
has twice this bound. A bounded exact coefficient reconstruction
then supplies the corresponding complete-remainder constant.

For a variation of the unintegrated interaction with unit norm,
the explicit interaction mark in that theorem gives the finite
bound \(3\delta_{\rm GOOD}+R_{\rm bad}\delta_{\rm compact}\).
It controls \(b_1\) and the corresponding full output variation;
it does not make \(b_1\) proportional to \(g^2\). In contrast,
\(a_0\) and \(c_0\) can be small when the actual difference from
the complete free chart is small on its complex mass disk.
Using \(D_b(0)+mI\) in place of that chart would introduce a free
mass-to-remainder term and would invalidate that inference.

The five nonscalar mass channels of the original asymmetric block
remain relevant coordinates. If they force \(q\) to be at least
the mass dilation, (7) may fail. The separately proved reflected
kernel identity removes those channels by an actual symmetry of
that different normalized map; its full interacting matching must
be established before importing that benefit here.

## 6. The physical Ward condition is a remaining input

The terminal graph \(h_N\) must be defined by the stated physical,
gauge-invariant renormalization condition, including all current,
defect and coincident-contact insertions and a nonzero physical
normalizer. The terminal source theorem gives quantitative tests
for that normalizer and the complete source dictionary. It does
not prove the required Ward numerator, its transversality, or that
the actual interacting output passes those tests.

At the present checkpoint, actual scalar/compact next-input
membership, the complex-mass marked interacting flow and that
physical terminal condition remain unproved. Therefore (8)--(14)
do not yet produce an actual bare critical trajectory or complete
B08. They identify a sharp sufficient contraction and its precise
missing full-output estimates while preserving every field and
interaction coefficient.
