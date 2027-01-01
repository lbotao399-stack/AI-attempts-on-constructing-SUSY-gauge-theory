# Local invariant radius control on a fully compact one-step field

Keep the actual unit pin \(M=D_W+Q^\dagger Q\), the physical \(\sqrt3\)
mean, all W5 tree paths, and the original thermal spin character.
Use full spin-color site blocks and the exterior norm of the
[unit-pin calculation](wilson_unit_pin_mean_radius.md).
For fixed sufficiently small signed mass, this note proves that
the contracting row bound has a local curvature test. Every other
gauge link may be arbitrary compact. The decomposition uses actual
supported coefficient atoms of the inverse and mean, so the bound
can be used before a gauge integral. The loss of the common radius
is localized to a fixed enlargement of the rough faces.

## Absolute supported inverses on the compact field

For clarity, the [compact inverse construction][compact] applies
directly to the one-step \(M\). The original cell Poincaré inequality
with its orthogonal path transports, stated in the
[weak-pin calculation](wilson_weak_pin_mean_radius.md), implies
\(\operatorname{Re}M\ge\gamma I\) uniformly on the entire compact
field at small \(|m|\). Its matrix has fixed finite range and bounded
operator norm \(C\) including all spin and color blocks. Choose
\(\lambda> C^2/(2\gamma)\) large enough that
\(S=I-M/\lambda\) is a uniform strict contraction on \(\ell^2\).
A fixed small complex polydisk of the local Pauli coordinates
preserves a bound \(q<1\) on \(\|S\|_{2\to2}\), since the actual
\(M\) consists of fixed-length local link functions.

Use the exact expression
\[
 M^{-1}=\lambda^{-1}\left(\sum_{n=0}^{J-1}S^n\right)
                                 \sum_{k\ge0}(S^J)^k .
 \tag{1}
\]
For a fixed \(J\), each entry of \(S^J\) is an actual function of
the links in its fixed radius-\(O(J)\) cover box.
Its uniform complex sup norm is at most \(q^J\), even when an
original link occurs several times on a small torus.
Cauchy estimates sum its coefficient suprema at a sufficiently
smaller common radius, with a factor at most two, because its box
has \(O(J^4)\) real link coordinates. An additional factor two
pays the exponential support weight of that whole box, using a
small positive exponent at fixed \(J\). At most \(C(1+J)^4\)
endpoints are possible, so choose \(J\) large first and this
weighted residual row and column norms are less than \(1/4\).
The endpoint counting and the entry bound are unchanged in the
column estimate. The head in (1) has finite weighted norms in
the same way.
Products keep the full union of consecutive boxes, connected
through their actual intermediate sites. This gives a full
connected atom decomposition with summed individual coefficient
bounds uniform in volume and arbitrary compact bases.
It works also with a slightly larger support exponent than the
one used below. In particular, the contribution of atoms joining
endpoints a distance \(r\) apart has a row tail \(C e^{-c r}\)
at the smaller exponent. This does not require treating the
numerical inverse as a local function of the background.

The skew covariance is \(M^{-1}C^{-1}\) with the same property.
If necessary pair each real-space atom with its charge transpose
at the reversed endpoints and average, using the skew identity
of the full matrix. This ensures that scalar entry budgets for
the Hafnian bound can be chosen symmetric. This does not change
the summed operator or the uniformity of the bounds.

## Localize the exact mean contraction

Let \(B^0=\sqrt3 M_0^{-1}Q_0^\dagger\) denote the exact cover
mean. It has an exponentially summable full-block row with
unweighted bound \(\kappa_0<3/4\), by the unit-pin calculation.
For each pair \(z,y\), choose a fixed shortest cover path
\(\pi(z,y)\) from the root of coarse cell \(y\) to fine site
\(z\). In a seam-free cover frame define
\(\widetilde B(z,y)=B^0(z,y)T_{\pi(z,y)}\) with the original
adjoint transport. Insert the spin character only when taking the
twisted image sum.
At real links every \(T\) is orthogonal. For the coefficient
norm at Pauli radius \(\rho\), a path of \(\ell\) steps has
increment bounded by \(e^{C\rho\ell}-1\).
This follows by multiplying the individual one-link power series
in the operator norm. Repeated use of a link introduces ordinary
Cauchy products in that mark. The marked support of a path has at
most \(C(1+\ell)\) sites and links. Exponential summability and
dominated convergence give
\[
  \|\widetilde B\|_{b,\rho;\mathrm{row}}
         \le \kappa_0+o(1),\qquad (b,\rho)\longrightarrow(0,0).
  \tag{2}
\]
The bound uses the sum of the coefficient suprema over all
compact real bases. It is valid for arbitrary curvature.

Put \(E=M\widetilde B-\sqrt3 Q^\dagger\). In each \((z,y)\)
entry, expand the finite-range terms of \(M(U,0)\) by their
literal paths, including the two paths in each pin contribution.
By the flat equation, subtract from every resulting path its
spin coefficient times the transport on \(\pi(z,y)\).
Apply the same subtraction to the \(-\sqrt3 Q^\dagger\) term.
The reference path pieces sum to zero at the stated endpoints.
The remaining atoms are those path differences and
\(m\widetilde B\). A difference is supported on the union of
its two actual paths. All path lengths are at most
\(C(1+d(z,y))\) and its flat spin coefficient has the
exponential row bound, also after a fixed local translation of
\(z\). The mass term has the bound from (2).

In particular, for all real bases, the absolute sum of difference
atoms spanning length greater than \(L\) is at most
\(C e^{-cL}\) at a sufficiently small fixed support exponent
and analytic radius. If the length is at most \(L\), both
paths and a plaquette filling of their comparison loop fit in
the cover box of radius \(C_1(1+L)\) about \(z\).
The filling uses at most \(C_2(1+L)^2\) elementary plaquettes.
It is obtained by commuting consecutive steps on the coordinate
lattice until the paths match. Each commutation inserts a conjugate
plaquette. At a real base, if every filling plaquette satisfies
\(\|I-\operatorname{Ad}(U_p)\|\le\delta\), the difference of
the two real transports has norm at most
\(C_2(1+L)^2\delta\), by telescoping orthogonal products.
The marked increment of this difference, independent of real
curvature, is at most
\(C\rho(1+L)e^{C\rho(1+L)}\).
Only the two original paths enter the support weight. The real
estimate uses the filling to bound their values.

Use the exact identity
\[
       B=\widetilde B-GE,\qquad G=M^{-1}.
       \tag{3}
\]
For an output row at fine site \(x\), call \(x\) good if the
real adjoint plaquette test holds throughout its cover box of
radius \(R\). Choose \(R>2C_1(1+L)\). For intermediate sites
\(z\) within distance \(R/2\) of \(x\), all the short
comparison fillings are in the good box. Long paths contribute
at most \(Ce^{-cL}\) uniformly. Intermediate sites farther
than \(R/2\) have an exponentially small absolute inverse row
tail by (1), and the residual there has bounded full row norm
on the entire compact field. The atoms of (3) retain the actual
joined supports. Thus the absolute marked row budget on the good
bases is bounded by
\[
   \kappa_0+o_{b,\rho}(1)
     +C\{e^{-c L}+e^{-cR/2}
                     + C_L(\delta+\rho)+|m|\}.
   \tag{4}
\]
In this bound each coefficient supremum can be taken over the
whole set of real bases good at \(x\). The restrictions at
the intermediate sites enter only the individual short-path
constant coefficients. All other factors have uniform all-compact
coefficient budgets. Choose \(L\) and then \(R\) large, then
take positive \(b,\rho,\delta\) and the signed mass margin
small enough. Equation (4) is at most a common \(\kappa_*<1\).
Equation (3) also gives a fixed finite bound \(K\) on each
remaining row over all compact bases. The same \(\kappa_*\) and
\(K\) apply on every thermal torus, including small periods:
periodize all atom labels against the original spin character
and sum winding contributions by the triangle inequality. Joining
identified support sites can only decrease support weights.
The finite inverse is the periodization of the cover inverse by
the finite-range identity and the uniform gap.

## Explicit penalty for the affected fermion sites

Use the sitewise projective exterior norm defined in the
unit-pin calculation. Let \(\Lambda\) be the full weighted
skew covariance row bound from (1), and \(H_\eta\) the
corresponding full original linear source shift row cost at the
chosen fixed source radii. For any fixed classification of
good and bad sites of the real base, a simple exterior input
of spatial occupations \(n_x\le12\) has image norm at most
its coefficient norm times
\[
 \prod_x \left(\sqrt{12\Lambda}+\kappa_xh+H_\eta\right)^{n_x},
 \qquad
 \kappa_x=
 \begin{cases}
     \kappa_* & x\text{ good},\\
     K & x\text{ bad}.
 \end{cases}
 \tag{5}
\]
Indeed there are at most twelve input vectors per site, and the
full supported hafnian estimate applies after choosing which of
the original factors are contracted. Each remaining factor
uses its own mean or source shift budget. Use decompositions into
simple wedges and the triangle inequality to take the
projective norm of a general input. The classification is only
an estimate on the real base set, so no indicator is
differentiated in the analytic coefficient norm.

With \(h\ge (\sqrt{12\Lambda}+H_\eta)/(1-\kappa_*)\),
the image costs at most
\[
              h^{\sum_x n_x}(1+K)^{\sum_{x\text{ bad}}n_x}.
 \tag{6}
\]
In particular \(\sum_{x\text{ bad}}n_x\le12\) times the number
of occupied original sites in the \(R\)-enlargement of the
rough faces. The Gaussian covariance, means, source shifts,
and their exact support labels are all included on both real
regions. Further estimates are needed for the interacting
connected output and the compact probability of overlapping
rough regions.

[compact]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_connected_20261124/extraction/global_compact_majorana_atoms.md
