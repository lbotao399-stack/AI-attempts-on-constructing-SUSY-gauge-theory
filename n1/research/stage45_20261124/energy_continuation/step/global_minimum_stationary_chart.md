# The global variational scalar equals the analytic stationary value near the full flat set

24 November 2026, Pacific date. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, agent curved_step.
Parent: Issue 72, Wilson–Majorana continuation.
Canonical input: 8316bf4e302d1e3c734f433907e174c983628666,
tree 14cf174860b37f6849d2dcc1cd18ddabf35d5ee9.

**Result.** For the actual one-step scalar action with the canonical
positive incoming reference, a sufficiently small total coarse
Wilson action puts every global minimizer into the unique analytic
stationary chart. The global variational scalar therefore equals
the complete analytic stationary value on that domain. The threshold
below is uniform in the starting free-family depth, coupling
\(0<g\le1/4\), and allowed flat holonomies.

For each fixed terminal volume this gives an explicit coordinate
neighborhood of the entire flat set. The coordinate radius contains
the displayed factor depending on terminal volume. It is not a
volume-uniform theorem on the full intrinsic small-plaquette domain.
The minimum defines a scalar reference only: every original gauge
field, Majorana component, source and compensating interaction remains
in the exact physical density.

The inputs are the actual global comparison in
[variational_scalar_comparison.md](../variational_scalar_comparison.md)
and the complete
[all-depth stationary-mean theorem](../../../stage40_connected_20261124/compact/all_depth_stationary_mean.md).
The local gauge-field words below use the original side-three
root forest, not another blocking map.

## 1. Exact root-forest words for every fine link

Let \(3X\) be a coarse root and \(r=(r_0,r_1,r_2,r_3)\), with
\(0\le r_\nu\le2\), the original fine offset. The root path goes
in the order
\[
 0^{r_0}1^{r_1}2^{r_2}3^{r_3}.
 \tag{1}
\]
Write \(P_X(r)\) for its full ordered transport. In the root-fixed
forest gauge, an internal edge in direction \(\mu\) has the exact
representative
\[
 P_X(r)\,U_{3X+r,\mu}\,P_X(r+\widehat\mu)^{-1}
       \qquad(r_\mu<2).
 \tag{2}
\]
For a boundary edge, \(r_\mu=2\); replace the endpoint root path
in (2) by the actual path from \(3X+3\widehat\mu\), with endpoint
offset \(r-2\widehat\mu\).
The staircase value is identity on internal edges and
\(\bar U_{X,\mu}\) on boundary edges.

For an internal edge, move the appended \(\mu\)-step left through
the later coordinate segments of (1). This uses precisely
\[
 \sum_{\nu>\mu}r_\nu\le6
 \tag{3}
\]
plaquettes. The resulting path is the root path to its endpoint.

For a boundary edge the same moves give three consecutive
\(\mu\)-steps. Move that full triple in front of the earlier
coordinate segments. The resulting path is the original straight
three-link path \(P_0(X,\mu)\), followed by the root path in the
neighboring cell. The exact number of plaquette occurrences is
\[
 \sum_{\nu>\mu}r_\nu+3\sum_{\nu<\mu}r_\nu
       \le 2(3-\mu)+6\mu\le18 .
 \tag{4}
\]
In particular earlier and later segments have different coefficients
in (4); no commutative reorder of link matrices is being assumed.

Each adjacent interchange has the exact identity
\[
\begin{split}
 &U_{x,\mu}U_{x+\widehat\mu,\nu}
   =U_{p(x;\mu,\nu)}
                   U_{x,\nu}U_{x+\widehat\nu,\mu},\\
 &U_{p(x;\mu,\nu)}
   =U_{x,\mu}U_{x+\widehat\mu,\nu}
             U_{x+\widehat\nu,\mu}^{-1}U_{x,\nu}^{-1}.
\end{split}                                                    \tag{5}
\]
If the whole path has a prefix before this interchange, its
plaquette is conjugated by that entire prefix. Successive uses
of (5) give an ordered product of these transported plaquettes.
Their complete root and endpoint transports remain.

The faces in each individual filling are distinct, and all lower
corners have coordinates in \(\{0,1,2\}^4\) relative to \(3X\).
For (3), each crossing uses a different later direction and position.
For (4), the additional crossings use earlier directions, and the
three distinct positions of the \(\mu\)-step. The earlier-direction
faces cannot coincide with the later-direction faces. Consequently
these distinct faces remain distinct on every compatible torus,
including a fine period of three; their relative lower corners
are distinct residues modulo three. The transports themselves keep
their full winding information.

The replay
[verify_global_minimum_chart_words.py](verify_global_minimum_chart_words.py)
verifies these statements as identities in the free group of
oriented fine edges. It checks all 324 original edges per cell,
including the 80 zero-filling forest edges. There are 216 internal
positions and 108 boundary positions. Their total filling sizes
are 324 and 648 respectively; their maxima are six and eighteen.
It checks each adjacent interchange and the complete telescoped
word, not just the endpoint or area count.

## 2. From the exact words to a relative-link estimate

All norms in this section are fundamental operator norms. The
Wilson normalization is exactly
\[
 S_W(U)=2\sum_p\|\mathbf1-U_p\|_{\rm op}^2 .
 \tag{6}
\]
Unitarity of every conjugating transport, the complete telescoping
identity, and Cauchy–Schwarz give for an internal edge
\[
 \|U_e^{\rm forest}-\mathbf1\|_{\rm op}^2
       \le6\sum_{p\text{ in its filling}}
                      \|\mathbf1-U_p\|_{\rm op}^2
       \le3 S_W(U).
 \tag{7}
\]
For a boundary edge,
\[
 \|U_e^{\rm forest}-P_0(X,\mu)\|_{\rm op}^2
       \le18\sum_{p\text{ in its filling}}
                       \|\mathbf1-U_p\|_{\rm op}^2
       \le9 S_W(U).
 \tag{8}
\]
The last inequalities use the distinct-face statement, rather
than ignoring repeated periodic occurrences.

The complete normalized kernel estimate of the global comparison
is
\[
 \sum_{X,\mu}\|\bar U_{X,\mu}-P_0(X,\mu)\|_{\rm op}^2
       \le48S_W(U)+\sum_{X,\mu}V_g(U,\bar U).
 \tag{9}
\]
It holds on the full compact cycle, including a canceled arithmetic
average. The original Haar denominator is retained.
Combining (8), (9), and the squared triangle inequality proves
for each boundary edge
\[
\begin{split}
 \|U_e^{\rm forest}-E_e(\bar U)\|_{\rm op}^2
 &\le18S_W(U)
          +2\|\bar U_{X,\mu}-P_0(X,\mu)\|_{\rm op}^2\\
 &\le114S_W(U)+2\sum_{X,\mu}V_g(U,\bar U).
\end{split}                                                    \tag{10}
\]
This bound also dominates (7). It applies separately to every
original nonforest link.

Use the unchanged constants \(c,M_{\rm gauge}\) of the positive
reference comparison, and denote its upper comparison constant by
\[
 C_{\rm gauge}=c+M_{\rm gauge}^2+1 .
 \tag{11}
\]
Thus
\[
 cS_W(U)\le S_j^+(U)\le C_{\rm gauge}S_W(U),\qquad0<c<1.
 \tag{12}
\]
For the full scalar action
\(\mathcal S_j(U;\bar U)=S_j^+(U)+\sum V_g(U,\bar U)\), equation
(10) gives the pointwise estimate
\[
 \|U_e^{\rm forest}-E_e(\bar U)\|_{\rm op}^2
                  \le\frac{114}{c}\mathcal S_j(U;\bar U).
 \tag{13}
\]
If \(U\) is any global minimizer, the actual staircase competitor
has action at most \(9C_{\rm gauge}S_W(\bar U)\). Hence
\[
\boxed{\quad
 \|U_e^{\rm forest}-E_e(\bar U)\|_{\rm op}^2
       \le\frac{1026C_{\rm gauge}}{c}S_W(\bar U)
       \quad\hbox{for every nonforest }e .
 \quad}                                                       \tag{14}
\]
No individual minimizing sector has been selected to obtain (14).
It holds for every global minimum.

## 3. Principal coordinates and a completely specified threshold

Use \(h_0,s_0,\mathcal M_S,B_C,\mathcal M_F,r_*,\delta_{\rm pos},
\rho_I\) of the actual stationary-mean theorem. In particular,
\[
\begin{split}
 &h_0=\frac c{13632},\\
 &r_*=\min\left\{\frac{s_0}{2},
       \frac{s_0^3}{128B_C\mathcal M_S},
       \frac{h_0s_0^3}{128\mathcal M_S}\right\}.
\end{split}                                                    \tag{15}
\]
Fix the definite allowed choices
\[
 \delta_*=\min\left\{\frac{\delta_{\rm pos}}2,
                      \frac{r_*}{8B_C\mathcal M_F}\right\},
 \qquad
 \rho_*=\min\left\{\frac{\rho_I}2,
                      \frac{r_*}{96B_C\mathcal M_F}\right\}.
 \tag{16}
\]
All are positive and independent of the starting depth, volume,
and \(0<g\le1/4\).

For any real SU(2) relative link choose its principal vector
\[
 E_e(\bar U)^{-1}U_e^{\rm forest}
       =\exp(iu_e\cdot\sigma/2),\qquad |u_e|\le2\pi .
 \tag{17}
\]
The exact chord formula and elementary sine bound give
\[
 \|\mathbf1-e^{iu_e\cdot\sigma/2}\|_{\rm op}
       =2\sin(|u_e|/4)\ge |u_e|/\pi .
 \tag{18}
\]
There is no logarithm ambiguity once the ensuing bound is below
\(r_*/2\).

Define the positive total-action threshold
\[
\boxed{\quad
 \varepsilon_{\rm total}
   =\min\left\{
      2\delta_*^2,\,
       \frac{c r_*^2}{4104\pi^2 C_{\rm gauge}}
            \right\}.
 \quad}                                                       \tag{19}
\]
If \(S_W(\bar U)<\varepsilon_{\rm total}\), each coarse plaquette
has chord below \(\delta_*\), because its squared chord is at
most \(S_W(\bar U)/2\). Equations (14), (18), (19) give, for every
global minimizer,
\[
 \max_e |u_e|^2
 \le\frac{1026\pi^2 C_{\rm gauge}}c S_W(\bar U)
                      <\frac{r_*^2}{4}.
 \tag{20}
\]
This is a direct real-coordinate estimate for arbitrary minimizing
configurations. It does not require their as yet unknown coarse
dependence to belong to a coefficient Banach space.

## 4. Pointwise uniqueness in the chart

The stationary theorem constructs \(u_{*,j}(\bar U)\), with its
full constant and nonconstant coarse coefficients, on (16).
Its complete rooted norm is at most \(r_*/2\); its actual real
value is therefore in the cube with every scalar component at
most \(r_*/2\).

To identify other global minima with that point, one needs
pointwise uniqueness, not merely uniqueness among bounded
coefficient series. Here it follows directly from the same
complete scalar action budget.

At the real staircase, let \(H_E\) be the full fine Hessian.
For each fixed real coarse field in (16),
\(H_E\ge h_0\mathbf1\).
The complete fine Taylor budget is \(\mathcal M_S\) at radius
at least \(s_0\). If the component maximum of a real \(u\) is
at most \(r\le s_0/2\), the entire degree-\(n\) Hessian remainder
has row sum bounded using
\[
 n(n-1)2^{-(n-3)}\le6\qquad(n\ge3).
 \tag{21}
\]
Indeed differentiation twice contributes at most \(n(n-1)\);
one undifferentiated factor is bounded by \(r\), and the other
\(n-3\) factors by the reserved half radius. Every term in a
given row has its original fine row anchor in its declared
support. The rooted action budget therefore bounds the sum
before a supremum is taken. Symmetry gives the same column bound.
Consequently, with additional slack,
\[
\begin{split}
 \left\|\nabla_u^2\mathcal S_j(Ee^{iu\cdot\sigma/2};\bar U)
                   -H_E\right\|_{\rm op}
 &\le\frac{6\mathcal M_S r}{s_0^3}\\
 &\le\frac{32\mathcal M_S r}{s_0^3}
                 \le\frac{h_0}{4}\qquad(r\le r_*).
\end{split}                                                    \tag{22}
\]
The infinite word sums and all fine derivatives converge absolutely
on this smaller chart by that same budget.

Thus the complete real action is strictly convex on the scalar
cube \(\max_{e,a}|u_e^a|\le r_*\), with Hessian at least
\(3h_0\mathbf1/4\). A global minimum satisfying (20) is an
interior point of this smooth chart, so all its original fine
partial derivatives vanish. The analytic stationary point and
that minimum belong to the same convex cube. Integrating the
positive Hessian along the segment between them proves they
coincide.

The original compact space has gauge-orbit copies. The assertion
is uniqueness of its root-forest representative, not removal of
those orbit variables from the physical measure. Gauge invariance
of the positive reference and the rooted kernel guarantees that
the exact root-fixed forest change preserves the scalar value.

We have proved
\[
\boxed{\quad
 \min_{\text{all compact }U}\mathcal S_j(U;\bar U)
       =\mathcal S_j(U_{*,j}(\bar U);\bar U)
 \quad\text{if } S_W(\bar U)<\varepsilon_{\rm total}.
 \quad}                                                       \tag{23}
\]
It includes arbitrary allowed holonomies. At a flat coarse field
the representative is exactly the flat staircase, while the
original fine orbit integrations still remain.

## 5. An analytic neighborhood of the entire flat set at fixed volume

The right side of (23) is the actual holomorphic stationary
composition already proved in the stationary theorem. Therefore
the continuous global variational scalar is real analytic on
the open real domain in (23). Its local complex extension is
that complete composition, with every stationary constant atom,
word support and winding transport retained. Equality of the real
functions identifies their analytic germs on chart overlaps.
The global minimum outside this domain remains the original
continuous variational function; no analytic claim there is made.

Here is an explicit common coordinate radius around every flat
coarse field on a terminal lattice of \(V_c\) sites. For the full
right Pauli coordinates about any such field, set
\[
 \rho_{\rm flat}(V_c)
 =\min\left\{\frac{\rho_*}{2},
                  \sqrt{\frac{\varepsilon_{\rm total}}{576V_c}}
       \right\}.
 \tag{24}
\]
A real four-link plaquette perturbation at component radius
\(\rho\) is a product of four conjugated increments; its chord
is at most \(2\sqrt3\,\rho\). Since there are \(6V_c\)
plaquettes, the exact sum bound is
\[
 S_W(\bar U)\le
 2(6V_c)(2\sqrt3\,\rho)^2=144V_c\rho^2.
 \tag{25}
\]
Thus the real open polydisc of radius \(2\rho_{\rm flat}(V_c)\)
is inside (23), and the corresponding complex stationary
composition is defined there by (16). At the smaller radius
\(\rho_{\rm flat}(V_c)\) all the original coefficient margins
remain. This works around every flat connection, without
requiring any of its individual link matrices or holonomies
to be close to identity.

The complete stationary-value estimate gives its fine-rooted
budget at most \(2\mathcal M_S\), or at most
\(162\mathcal M_S\) after the explicit factor 81 conversion
to a coarse root. These are the already proved supported
composition bounds for the actual value now identified in (23).
The finite-width normalized kernel is unchanged. In particular
its quadratic correction is not replaced by the zero-width
classical free Hessian.

The factor \(V_c\) in (24) is essential to this consequence.
A bound on each separate plaquette at a fixed positive radius
does not bound their total action by (19) uniformly in volume.
Neither (23) nor (24) settles the volume-uniform intrinsic
small-curvature closure required by the full physical induction.

## 6. The physical density and the remaining task

The reference is still the minimum over the full compact space.
The exact physical factor after introducing it is
\[
 e^{-\min\mathcal S_j/g^2}
 \exp\!\left[-\frac{\mathcal S_j(U;\bar U)
                         -\min\mathcal S_j(\,\cdot\,;\bar U)}{g^2}
       \right],
 \tag{26}
\]
together with the original normalized gauge-kernel constant,
all fine Majorana kernels, interactions, sources and Haar variables.
Equation (23) supplies its actual local analytic scalar reference;
it does not discard the second factor in (26), restrict its
integration domain, or identify the fine source hierarchy with
a terminal reference hierarchy.

The variational reference retains the global two-sided Wilson
comparison from the companion note and now has the analytic
identification (23). Still required are the complete coefficient
bound for the resulting interacting remainder, compatible
physical source transport and normalization, the next-input
domain at growing volume, and the actual mass trajectory.
No criterion status or score change is asserted.

Executed exact replay:

    python3 -I -B n1/research/stage45_20261124/energy_continuation/step/verify_global_minimum_chart_words.py

The replay passed. Its complete output is
[global_minimum_chart_words_certificate.json](global_minimum_chart_words_certificate.json).
It proves the finite word and residue statements used above.
The minimum identification, uniform constants and analytic
domain are the separate arguments in Sections 2–5.
