# The complete eliminated Gaussian factor on flat histories

**24 November 2026. Human operator:** Li Botao. **AI author:** ChatGPT
GPT-6 Astra Pro, source agent. **Task:** stage45-energy-rough-20261124.
**Route and gate:** Wilson–Majorana; a bounded contribution to C14/C15.
**Live task:** [Issue 91](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/91),
child of Issue 72. **Input commit:**
8316bf4e302d1e3c734f433907e174c983628666, tree
14cf174860b37f6849d2dcc1cd18ddabf35d5ee9.

This note proves a bound, uniform in the number of eliminated scales, on
the flat-holonomy variation of the actual scalar Gaussian factors in the
admitted reference split. The scalar vacuum is retained exactly.
The terminal physical Pfaffian, all its zero sectors, and the complete
source polynomial remain outside these lifted logarithms.

The result does not prove that the physical nonlinear output satisfies
the next input requirements, or that its mass parameters lie in the
displayed reference interval.

## 1. The exact factors and their already proved budgets

Use the exact split (2)–(5) of
[exact_next_input_bounds.md](../../stage45_interface_20261124/background/exact_next_input_bounds.md).
At step \(j\), the eliminated reference has the actual frozen centered
gauge Hessian \(H_{E,j}(0)\), with its declared positive physical length
cutoff if one was chosen, and
\[
 L_{*,j}=D_j^+(U_{*,j})+m_j+Q^\dagger Q,
 \qquad |m_j|\le\frac1{8M_f},\qquad M_f=4374\pi^2.
 \tag{1}
\]
The Hessian in (1) is not replaced by the distinct stationary Hessian.
Every removed positive tail and the opposite fermion stabilization
remain in the exact interaction, with their original signs.

The complete scalar Gaussian contribution is
\[
 -\frac12\operatorname{Tr}\Log H_{E,j}(0)
       +\log\frac{\operatorname{Pf}(CL_{*,j})}{\operatorname{Pf}C}.
 \tag{2}
\]
The positive branches and their identity endpoints are fixed by
[all_depth_reference_budget.md](../../stage40_connected_20261124/extraction/all_depth_reference_budget.md),
equations (2)–(9). Its constants \(L_{H,\mathrm{all}}\),
\(L_{\mathrm{Pf},\mathrm{all}}\), \(C_{\mathrm{mean}}\), and
\(a_{\mathrm{ext}}>0\) are used without replacement. In particular,
\[
\begin{split}
L_{H,\mathrm{all}}
 &=
 \Lambda_{H,\mathrm{root}}(M_H+e^{a_H})
 +\Lambda_{H,\mathrm{row}}(M_H+12e^{a_H}),\\
L_{\mathrm{Pf},\mathrm{all}}
 &=
 \frac12\left[
 \Lambda_{f,\mathrm{root}}^{\mathrm{hom}}D_{f,\mathrm{row}}
 +\Lambda_{f,\mathrm{row}}^{\mathrm{hom}}D_{f,\mathrm{root}}\right],\\
C_{\mathrm{mean}}
 &=
 e^{64b}\left[
 33^4+12\left(\frac{1+e^{-4b}}{1-e^{-4b}}\right)^4\right].
\end{split}
\tag{3}
\]
Here \(b\) is the support reserve selected in that reference theorem;
it is not a scale factor. All inverse constants in (3) are its
explicit finite polynomial and exact remainder constants, not assumed
inverse norms.

At its common positive coarse coefficient radius, a sufficient
coarse-rooted bound for the complete scalar atoms of (2) is
\[
 81\left[\frac12L_{H,\mathrm{all}}
                  +C_{\mathrm{mean}}L_{\mathrm{Pf},\mathrm{all}}\right].
 \tag{4}
\]
The factor \(81\) is the source's actual fine-to-coarse root conversion.
Each support contains every coarse link on which the function depends,
both endpoints of those links, all matrix endpoints, and the full
connecting paths. Cover occurrences and winding paths are retained.
The norm in (4) sums every Taylor coefficient with its original radius
and the weight \(e^{a_{\mathrm{ext}}|Y|}\) before taking the root bound.
In particular it bounds the real zero-degree supremum. No new order of
supremum and summation is used.

The explicit measure factor at this step is still
\[
\begin{split}
k(g_j)={}&732\log g_j-610\log2-122\log\pi-6\log3\\
 &+\frac{16}{g_j^2}-4\log Z(4/g_j^2),\\
Z(t)={}&\sum_{n=0}^{\infty}
                  \frac{(t^2/4)^n}{n!(n+1)!}.
\end{split}
\tag{5}
\]
This includes all 244 nonforest links, 732 real gauge variables,
twelve retained Majorana coordinates per cell, and the original
normalized gauge-kernel constants.

## 2. Gauge invariance of the actual complete trace atoms

Here an atom is a complete matrix function or a complete closed trace,
before its scalar Taylor coefficients are bounded. An individual
coordinate coefficient need not be invariant. No averaging
construction is made.

For the gauge Hessian, the input atoms are the second derivatives of
the complete gauge-invariant scalar words or complete positive word
pairs in the chosen reference. A change of cell-root gauge acts by
orthogonal adjoint matrices on the complete fine tangent coordinates.
Consequently each complete Hessian block transforms by that matrix
at its first endpoint and the inverse matrix at its second endpoint.
The identity has the same transformation law. Selecting entire words
by their fixed geometric length, including a declared positive
physical cutoff, preserves this law.

For the Majorana operator, every complete covariant path atom,
including its full spinor matrix and temporal character, has the
same endpoint transformation law. The complete forest terms in
\(Q^\dagger Q\) have it as well. The stabilizing scalar is gauge
invariant and multiplies the identity on the entire spinor and color
space.

The construction in
[strong_compact_inverse_envelopes.md](../../stage40_connected_20261124/extraction/strong_compact_inverse_envelopes.md)
uses complete finite powers \(S^n\), their complete polynomial \(T\),
the entire long remainder, and products at the summed endpoint.
Every one of these operations preserves endpoint covariance.
The geometric boxes assigned to the complete powers contain every
variable on which they depend. Taking the final closed trace in
the two homotopy integrals therefore gives a gauge-invariant scalar
atom on its actual connected support. The final scalar-entry
coefficient estimate, including its factor 144, is a bound on these
functions and does not change their construction.

For the stationary substitution, only its exact value on a flat
background is needed. Equation (6) of
[all_depth_stationary_mean.md](../../stage40_connected_20261124/compact/all_depth_stationary_mean.md)
gives \(F_j=0\) when the coarse curvature and coarse displacement are
both zero. The normalized kernel force at its staircase is exactly
zero. Uniqueness in the stationary theorem then gives
\[
                         U_{*,j}=E_j
 \quad\hbox{on every flat coarse field.}
 \tag{6}
\]
Thus the Pfaffian in (2), on the set under consideration, is the
Pfaffian of the actual complete covariant operator at \(E_j\).
Its trace atoms can be taken directly from that operator, before
any stationary Taylor decomposition. The direct terms are included
in the full absolute substitution budget (3)–(4); retaining that
larger budget is sufficient. No equivariance of a separately selected
coordinate coefficient of the stationary map is assumed.

These statements use full blocks and complete scalar trace atoms.
They leave the original coefficient radius and constants in (3)–(4)
unchanged.

## 3. Which supports can detect a flat holonomy

Let the coarse periods at one step be positive integers \(N_\mu\).
Write \(N_{\min}=\min_\mu N_\mu\) for their shortest period. A closed
path with nonzero winding visits at least \(N_{\min}\) distinct
vertices: in a direction with nonzero winding, the path must visit
every residue class of that coordinate. This remains true for
period one. A support retains its full edges and winding data;
periodic endpoint identifications do not replace a winding path by
a point.

If a support has fewer than \(N_{\min}\) vertices, every cycle in
its graph has zero winding. On a flat connection its complete
parallel transport around every such cycle is the identity. Choose
a spanning tree only to perform a gauge change on this graph:
transporting along that tree makes all its links identity, because
the remaining cycle transports are identity. Extend the vertex gauge
change to the other lattice vertices arbitrarily.

The gauge invariance proved in Section 2 then gives, for each such
complete scalar atom,
\[
                 \text{atom}(\bar U)=\text{atom}(\mathbf1).
 \tag{7}
\]
This is an equality of complete functions evaluated on flat fields.
It makes no assertion about the invariance of separately selected
Taylor coefficients. Neither gauge orbits nor any physical fields
are omitted from an integral.

Consequently, if \(V_c\) is the number of coarse sites at this step,
(4) gives the exact bound
\[
\begin{split}
\Bigg|&
-\frac12\operatorname{Tr}\Log H_{E,j}(0;\bar U)
 +\log\frac{\operatorname{Pf}(CL_{*,j}(\bar U))}
                {\operatorname{Pf}C}\\
&+\frac12\operatorname{Tr}\Log H_{E,j}(0;\mathbf1)
 -\log\frac{\operatorname{Pf}(CL_{*,j}(\mathbf1))}
                {\operatorname{Pf}C}
\Bigg|\\
&\le
 162V_c
 \left[\frac12L_{H,\mathrm{all}}
              +C_{\mathrm{mean}}L_{\mathrm{Pf},\mathrm{all}}\right]
                  e^{-a_{\mathrm{ext}}N_{\min}} .
\end{split}
\tag{8}
\]
The semicolon in \(H_{E,j}(0;\bar U)\) merely displays the coarse
background of the same frozen centered Hessian. To prove (8), bound
the difference of the two atom values by twice its existing
zero-degree envelope, keep only supports of size at least
\(N_{\min}\), and sum the rooted estimate over the \(V_c\) roots.
Counting a support more than once only enlarges this upper bound.

## 4. Exact sum over every eliminated level

Fix terminal periods \(N_\mu\) and terminal volume
\(V=\prod_{\mu=0}^3N_\mu\). Consider any number \(J\) of eliminated
steps. Looking backwards from the terminal lattice, the coarse
periods of the eliminated factors are
\[
 (3^\ell N_\mu)_{\mu=0}^3,\qquad
 V_c=3^{4\ell}V,\qquad 0\le\ell<J.
 \tag{9}
\]
These are the coarse support units of (4), not the finer units
inside a block. A coherent flat history has the corresponding
retained holonomies at every level. Bound (8) in fact holds
separately for every flat choice at each level.

For every \(a_{\mathrm{ext}}>0\),
\[
\begin{split}
\sum_{\ell=0}^{J-1}
 3^{4\ell}e^{-a_{\mathrm{ext}}3^\ell N_{\min}}
&\le
\frac{120}{(a_{\mathrm{ext}}N_{\min})^5}
                  \sum_{\ell=0}^{J-1}3^{-\ell}\\
&\le\frac{180}{(a_{\mathrm{ext}}N_{\min})^5}.
\end{split}
\tag{10}
\]
The first inequality is precisely
\(e^x\ge x^5/5!\) for \(x>0\); the second uses
\(\sum_{\ell\ge0}3^{-\ell}=3/2\). There is no limit exchange with a
conditionally convergent atom expansion.

Combining (8)–(10) bounds the logarithm of the accumulated flat
Gaussian factor divided by its identity-background value by
\[
 \boxed{
 \frac{29160\,V}{(a_{\mathrm{ext}}N_{\min})^5}
 \left[\frac12L_{H,\mathrm{all}}
              +C_{\mathrm{mean}}L_{\mathrm{Pf},\mathrm{all}}\right].
 }
 \tag{11}
\]
This constant is independent of \(J\), the eliminated ultraviolet
cutoff, and every allowed flat holonomy. It depends on the fixed
terminal geometry and the explicit reference constants.

The exact identity-background factor itself is
\[
\exp\!\left\{\sum_{j=0}^{J-1}
 \left[
 k(g_j)V_{j+1}
 -\frac12\operatorname{Tr}\Log H_{E,j}(0;\mathbf1)
 +\log\frac{\operatorname{Pf}(CL_{*,j}(\mathbf1))}
                 {\operatorname{Pf}C}
 \right]\right\}.
\tag{12}
\]
No bound uniform in \(J\) is asserted for (12). It is retained
multiplicatively, with exactly the same value in the empty-source
coefficient and in every other coefficient. It cancels only in a
ratio formed from the same physical unnormalized density.
The original classical scalar term, retained quadratic, Haar terms,
all reference compensators, and the complete interacting logarithm
are still the other terms in the exact split.

## 5. Terminal zeros and the remaining physical estimate

Every logarithm used here belongs to an eliminated lifted operator
or the positive gauge Hessian. There is no logarithm or inverse of
the unlifted physical terminal operator \(D_j^{\mathrm{cov}}+m\).
The latter can have zero modes. Its Pfaffian and every complementary
Pfaffian coefficient are retained as finite polynomials, including
the full saturation coefficient.

[complete_terminal_energy_bound.md](complete_terminal_energy_bound.md)
proves a complete energy-weighted polynomial estimate for the actual
positive terminal reference. Its optional bounded scalar multiplier
requires a bound on all compact terminal fields. Equation (11)
does not establish that hypothesis for the full generated Gaussian
functional. No extension of a function from the flat set to the
whole compact field space is being used to assert such a bound.

In particular, (11) is not a bound on the change of the whole
Gaussian functional away from flat histories. A local quadratic
energy bound would have to control its complete coefficient
envelopes, with their actual supports. The finite suffix identities
of
[three_curvature_word_remainder.md](../../stage45_20261124/compact/three_curvature_word_remainder.md)
give that conclusion for word families with a proved absolute word
budget. The inverse construction used above instead exploits
complete finite-block cancellations. Expanding all its blocks into
absolute individual paths is not justified by (3). No additional
plaquette-energy estimate, C12 activity bound, mass trajectory, or
C14/C15 completion is inferred from this note.

## 6. Finite certificate

[verify_gaussian_holonomy.py](verify_gaussian_holonomy.py) checks
complete closed-trace identities on finite covariant cycle kernels
with all twelve internal coordinates retained, exact gauge changes,
the winding threshold, the lacunary-sum arithmetic, and the terminal
weight comparison used in the companion note. It is a finite check
of these identities, not a proof of the infinite-level theorem or
an additional physical Wilson computation. Its exact output and
scope are recorded in
[gaussian_holonomy_certificate.json](gaussian_holonomy_certificate.json).
