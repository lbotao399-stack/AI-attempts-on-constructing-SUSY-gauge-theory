# Small energy envelopes, trace charges, and a fixed compact GOOD angle

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
compact-complement agent. Parent: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

The fixed-radius improvement was proposed by the quartic agent. The trace
estimate below records its Gaussian input explicitly. It avoids charging
the full worst-case cut determinant to a weak long atom. The exponential
coefficient construction is the one proved in
[coefficient_energy_exponential.md](coefficient_energy_exponential.md).

## 1. A trace estimate after the strong compact cuts

Consider any of the complete real forest Gaussian covariances in the
positive-cut theorem. Write it as \(C\), and let \(V\ge0\) be the sum
of the original strong rough-cut matrices. Suppose the already proved
simultaneous tilted precision satisfies
\[
                         C^{-1}-pV\ge\delta_0 I,
                 \qquad p>1,\quad\delta_0>0.
 \tag{1}
\]
No conditional exterior law occurs in (1). Put in addition a sum
\(W=\sum_iW_i\ge0\) of weak energy-envelope matrices, subject to
\[
                              pW\le\delta_0 I/2.
 \tag{2}
\]
The Gaussian tilted by \(pV\) has covariance at most \(\delta_0^{-1}I\).
Its exact determinant ratio for the extra tilt is
\[
 \det\left(I-p(C^{-1}-pV)^{-1/2}
                     W(C^{-1}-pV)^{-1/2}\right)^{-1/2}.
 \tag{3}
\]
Every eigenvalue of the matrix subtracted from the identity lies in
\([0,1/2]\). The scalar inequality \(-\log(1-t)\le2t\) on this
interval therefore gives
\[
 \boxed{\displaystyle
 \mathbb E_{C^{-1}-pV}e^{p\phi^TW\phi/2}
                         \le\exp[p\operatorname{Tr}W/\delta_0].}
 \tag{4}
\]
After taking the \(p\)-th root, the charge for an individual weak
matrix is exactly bounded by
\(\exp[\operatorname{Tr}W_i/\delta_0]\). It is not the much larger
uniform charge \((q-1)^{\operatorname{rank}W_i/(2p)}\).
The remaining simultaneous precision is at least \(\delta_0/2\).

This argument uses the whole sum \(W\). Its determinant bound then
factors because the trace is additive; independence between different
weak factors is neither used nor asserted. The bound is uniform under
every admissible forest multiplier and every original rough family.

## 2. Complete Taylor remainders as energy coefficients

Let one actual positive reference atom have complete fine Taylor
coefficient budget \(M_i\) at a positive component radius \(s_0\).
Retain its entire coarse coefficient and support labels in this budget.
Its constant and homogeneous linear terms vanish. Remove its exact
quadratic polynomial, and denote the complete remaining expression by
\(R_i(v)\). All its fine degrees are at least three.

On the full product of fine balls \(|v_e|\le r\le s_0\), the absolute
monomial sum gives separate coefficient energy envelopes with total
\[
 \boxed{\displaystyle
 |R_i(v)|_{\rm env}\le
                  \frac{M_i r}{s_0^3}
                      \sum_{e\ \rm in\ its\ footprint}|v_e|^2.}
 \tag{5}
\]
To verify it, take a monomial of degree \(n\ge3\), reserve two factors
for the displayed squared norm, and bound its other \(n-2\) factors by
\(r s_0^{n-3}\). Then sum all original absolute coefficients. This
operation is performed on each canonical coefficient before summing the
coarse/source algebra. The hard GOOD indicator can multiply the result
without changing it; no derivative of that indicator is taken.

After \(v=g\phi\), the ratio \(R_i(g\phi)/g^2\) has the same energy
constant \(M_i r/s_0^3\), independent of the size \(r/g\) of the
Gaussian domain. Hence the exponential lemma applies to this ordinary
nonlinear GOOD remainder with a positive diagonal reserve \(2\kappa_i\)
on its actual integrated footprint. There is no estimate of the form
\(\exp(M_i r^3/g^2)\) in this construction.

## 3. Summable reserves for the actual long gauge atoms

Let \(D_i\) be the number of real Gaussian coordinates on the integrated
footprint of atom \(i\), and let \(Y_i\) be its full declared connected
support, including all coarse arguments. Suppose the following explicitly
computed positive moment is finite:
\[
 \mathcal M=
 \sup_x\sum_{i:\,x\in Y_i}
       e^{2a|Y_i|}\sqrt{M_i}(D_i+1).
 \tag{6}
\]
For the gauge atoms below this is verified directly from their path
coefficients; it is not inferred for an arbitrary abstract Banach series
by taking square roots of its coefficient norm.

Choose
\[
 \kappa_0\mathcal M\le
       \min\left\{\frac{\delta_0}{16p},\frac{h}{32\pi^2}\right\},
 \qquad
 \kappa_i=\frac{\kappa_0\sqrt{M_i}}{D_i+1},
 \qquad W_i=2\kappa_i I_{\mathrm{footprint}(i)}.
 \tag{7}
\]
Zero-budget atoms may be omitted because they are identically zero.
For every selected family, the scalar diagonal row sum obeys
\[
        p\sum_iW_i\le\delta_0 I/8,
                 \qquad \sum_i\kappa_i I\le hI/(32\pi^2).
 \tag{8}
\]
Thus (2) has additional slack and the compact confinement reserve is
also preserved. The whole-family statements hold without disjointness
within one coalesced activity, since they follow from the rooted sum (6).

Choose a fixed physical GOOD angle satisfying
\[
                       0<r\le
      \min\left\{s_0,\frac{\kappa_0s_0^3}{2\mathcal M}\right\}.
 \tag{9}
\]
Then the energy ratio for each exponential factor is at most one half:
\[
 \frac{M_i r}{\kappa_i s_0^3}
       =\frac{r\sqrt{M_i}(D_i+1)}{\kappa_0s_0^3}\le\frac12.
 \tag{10}
\]
The exact exponential coefficient envelopes and the weak trace charge
therefore give the complete rooted bound
\[
 \boxed{\displaystyle
 \sup_x\sum_{i:\,x\in Y_i}e^{2a|Y_i|}b_i
       \exp[\operatorname{Tr}W_i/\delta_0]
       \le\frac{2e^{1/8}\,r\mathcal M}{\kappa_0s_0^3}.}
 \tag{11}
\]
Indeed \(b_i\le2r\sqrt{M_i}(D_i+1)/(\kappa_0s_0^3)\), and
\(\operatorname{Tr}W_i/\delta_0
\le2\kappa_0\sqrt{M_i}/\delta_0\le1/(8p)<1/8\).
If root placement inside a coefficient's extra support is required, use
the marked version (7) of the exponential lemma; it changes only the
factor two to four when the energy ratio is at most one half.

In particular a specified target \(\varepsilon>0\) is achieved by
adding the explicit restriction
\[
                   r\le
       \frac{\varepsilon\kappa_0s_0^3}{4e^{1/8}\mathcal M}.
 \tag{12}
\]
This choice is positive and independent of the coupling, depth, and volume.

## 4. Verification of the square-root moment for positive gauge pairs

Use the exact positive gauge decomposition and curved compensation of
[positive_reference_localization.md](positive_reference_localization.md)
and [all_depth_relative_centering.md](all_depth_relative_centering.md).
The fixed core and local/filling terms can be grouped into finitely many
positive atoms per cell. They have a fixed finite support and an explicit
finite coefficient budget, so their contribution to (6) is finite
independently of \(j\) and \(L\).

For the remaining pair atom, let
\(\ell=2(|y|_1+|z|_1)+8\). Its declared support has at most \(\ell\)
fine sites and at most \(12\ell\) real coordinates. Its original
absolute word coefficient is at most
\(8A^2e^{-\sigma_+(|y|_1+|z|_1)}\).
The original relative atom, its full centered curvature error, and its
quadratic compensation may be grouped into one positive atom on that
same support. Each of their complete coefficient budgets is bounded
by the original word majorant, with the two fine derivatives and all
quadratic coordinates paid explicitly. A sufficient common bound is
\[
 M_{y,z}\le
 1664A^2\ell^3
       \exp[12s_0\ell-\sigma_+(|y|_1+|z|_1)].
 \tag{13}
\]
For completeness, the multiplier is
\(16(1+\ell^2D_i)\) times the original absolute word coefficient:
the original atom and its physical-relative difference cost at most
three word budgets; the compensation has coefficient at most
\(\delta\ell^2/4\) times the word coefficient on every one of its
\(D_i\) coordinates; at radius at most one this is covered by the
displayed factor sixteen. Since \(D_i\le12\ell\) and \(\ell\ge1\),
\(16(1+12\ell^3)\cdot8\le1664\ell^3\).
The exponent \(12s_0\ell\) conservatively includes independent fine
increments, local staircase coarse increments, and the two inserted
relative-plaquette words. Constants and every Taylor degree are included.

Take \(s_0\le\min\{1/15360,\sigma_+/96\}\) and
\(a\le\sigma_+/32\). Since \(\sqrt{1664}<41\) and
\(\ell^{3/2}\le\ell^2\), counting six orientations and at most
\(\ell\) translated root anchors gives the explicit pair contribution
\[
 \mathcal M_{\rm pair}\le
 3198A e^{48s_0+16a}
   \sum_{y,z}\ell(y,z)^4
                    e^{-\sigma_+(|y|_1+|z|_1)/4}.
 \tag{14}
\]
Here \(3198=6\cdot13\cdot41\). The eight-dimensional geometric
sum is finite with the concrete bound
\[
 \boxed{\displaystyle
 \mathcal M_{\rm pair}\le
 3198A e^{48s_0+16a+\sigma_+/8}
       8^4\,4!\left(\frac8{\sigma_+}\right)^4
       \left(\frac{1+e^{-\sigma_+/8}}
                  {1-e^{-\sigma_+/8}}\right)^8.}
 \tag{15}
\]
Indeed \(\ell\le8(|y|_1+|z|_1+1)\), and the fourth positive
exponential term bounds the fourth power with the additional reserved
decay \(\sigma_+/8\). This calculation verifies the actual tail moment
required in (6). It is stronger than merely asserting that an unspecified
interaction has summable square-root coefficients.

For an entirely explicit finite-core contribution, group its complete
finite positive atoms per coarse cell and define the finite numbers
\[
\begin{split}
 V_c&=(2N+9)^4,\qquad D_c=12V_c,\qquad \ell_N=4N+8,\\
 B_c&=972M^2e^{12s_0\ell_N}
       +[972(c+M^2)+3888]e^{96s_0}+10002,\\
 M_{\rm core}&=16(1+\ell_N^2D_c)B_c.
\end{split}
 \tag{16a}
\]
The coefficient \(972=81\cdot6\cdot2\) counts all fine anchors and
orientations in a cell and the core or local square word budget two;
\(3888=81\cdot6\cdot8\) pays the complete quartic words. The original
averaged filling budget is below 5000 per cell at radius \(1/480\).
The doubled fine and local coarse slots at the smaller radius chosen
here fit within that word majorant, including the unreduced nineteen-link
paths; the displayed 10000 allows a further factor two. The final two
pays both signs of the on-site compensating quadratics. The factor
\(16(1+\ell_N^2D_c)\) bounds the complete centered curvature errors
and their explicit quadratic compensations exactly as in (13). It also
enlarges the other positive budgets, which is harmless. The connected
box of these grouped atoms contains at most \(V_c\) fine sites.

A sufficient contribution to (6) is consequently
\[
 (2N+9)^4\sqrt{M_{\rm core}}
       [12(2N+9)^4+1]e^{2a(2N+9)^4}.
 \tag{16}
\]
The number of translated coarse anchors whose box contains a fixed fine
root is at most \(V_c\); this explains its first factor. Adding (15)
and (16) gives one fully specified \(\mathcal M\) for (6), uniform in
depth and in every retained length \(L\). No later unknown interaction
is used to define it.

For the actual staircase coarse-background norm, fill every visited
coarse cell by all its 81 fine sites. A boundary staircase link uses
the coarse edge between the cells already visited by that fine link,
so this fill contains its true coarse arguments. The filled support
has cardinality at most 81 times the original one, and a new root
permits at most 81 original fine roots. The integrated footprint and
its coordinate count \(D_i\) do not change. Consequently the actual
physical moment obeys
\[
 \boxed{\displaystyle
 \mathcal M_{\rm filled}\le
          81(\mathcal M_{\rm pair}+\mathcal M_{\rm core}),
             \qquad a_{\rm filled}=a/81.}
 \tag{16b}
\]
Use these filled values in (6)–(12) when applying them to the full
coarse analytic norm. This same moment gives the whole positive-list
coefficient bound \(\mathcal M_{\rm filled}^2\): a positive sum of
squares of the nonnegative square-root weights is at most the square
of their sum. Hence \(2\mathcal M_{\rm filled}^2/s_0^2\) is a
conservative Hessian coefficient row and rooted budget for every
selected positive subfamily. The bound for the unsplit physical
Hessian alone would not justify such a selection.

## 5. Fixed-angle compact suppression

Define GOOD by the original full balls \(|v_e|\le r\), with the fixed
positive angle selected above. In Gaussian variables this is
\(|\phi_e|\le R\), where
\[
                                  R=r/g.
 \tag{17}
\]
This changes only the exact good/bad identity inserted into the same
compact integral. Every variable, source, and compact configuration remains.
The compact normalization proof of the exponential lemma now gives
\[
 \boxed{\displaystyle
 q_{\rm compact}(g)=
 \left(\frac{\pi^3}{2\sqrt2}\right)^{244}
                 \exp[-h r^2/(2\pi^2g^2)].}
 \tag{18}
\]
No powers of \(g\) remain from Haar/Gaussian normalization. The complete
weak-growth reserve (8) is smaller than the one already allowed in that
proof. The full strong rough cut still has its original rank charge.

After the weak tilt the covariance is at most \(2\delta_0^{-1}I\).
Evaluate the finite-collar density comparison with this reduced precision.
If its additional quadratic coefficient is \(\eta\), its correct
dimensionless parameter is now
\(t=8p\eta/\delta_0<1\), rather than the former
\(4p\eta/\delta_0\). Reduce the constant covariance tail and complex
radius to meet that positive target. With this further reserve, the
joint Gaussian hard-cutoff argument retains the explicit block charge
\[
        2^{d_b/(2p)}
           \exp[-(1-t)\delta_0r^2/(8p g^2)]
 \tag{19}
\]
for every disjoint tested physical block of dimension \(d_b\). No
independence of the tested blocks under the tilted law is required.

The complete fine-Pfaffian logarithm variation on a centered GOOD chart
is bounded by its already proved constant times \(r\); the exact Haar
variation is bounded by its coefficient constant times \(r^2\). Both
can therefore be made small by the same positive radius selection, with
every source coefficient retained. Source radii have their own fixed
positive choices. A full final activity estimate must insert their actual
constants rather than identify them with the scalar constant in (11).

The logarithmic collar costs from the all-depth reference are paid even
more strongly by (18)–(19). For example, setting
\(b>0\) to the smaller of their actual suppression constants, their
common factor \(\exp[-b/g^2+C(1+\log(1/g))^4]\) is bounded by
\(\exp[-b/(2g^2)]\) at an explicit positive coupling: the sufficient
condition (24) of the localization theorem already implies this because
\(g^{-2}\ge g^{-1/4}\) for \(g\le1\).

## 6. Scope

This note proves the coefficient energy mechanism, the weak determinant
trace charge, and the stronger actual compact suppression produced by a
fixed physical GOOD angle. The original first-step matching with its
coupling-dependent angle remains valid separately.

The complete first-step assembly and the uniform all-depth interacting
input theorem still require their exact combined scalar/source budgets,
cutoff choices, and support conversions. A summable bare component bound
does not establish an actual running-coupling trajectory or actual
next-scale input membership.
