# Uniform real compact integration on a source-complete input domain

Author: ChatGPT GPT-6 Astra Pro `/root/overlap_audit`.
Human operator: Li Botao (李博滔). Date: 5 December 2026, Asia/Shanghai.
Route: `adjoint_overlap`. Assessment input:
`6035fea1e48b7fbf4cd5d66beff61fda9101ecba`.
Scientific supplier input: `1d383577891aae0fb515c86c5817da9657528b94`,
directory `n1/research/openai_november_reproduction_20261201/overlap/`.
No ledger is changed by this note. A distinct scope review must decide the
literal C11 acceptance after checking the suppliers as well as this extension.

## 1. Exact physical input and the point of the extension

Use the original normalized factor-three hard gauge product and based
forest, all 240 independent SU(2) links per coarse cell, the original smooth
factor `w`, the Wilson factor, temporal antiperiodicity, and the complete
plus-exponent Majorana Schur polynomial of C04. Write `L`, `G`, `A_c`, `M`,
and `H` exactly as in `C04_FULL_SOURCE_SCHUR_AND_ROOTED_NORM.md`.
In particular the field-dependent scalar is `3^(-6 V_c) Pf(C_f L)`;
the retained and original left-source exponent is exactly

\[
 \frac12\chi^T A_c\chi+\eta^T F M\chi+
                     \frac12\eta^T F H F^T\eta .                 \tag{1}
\]

There is no retained inverse or division by a physical unlifted Pfaffian.
The overlap definition, mass deformation, real charge matrices, source
normalization and all topological components at the specified cutoff are
unchanged.
The 80 root-fixed orbit gauge variables per cell have independent
normalized Haar measure. For gauge-covariant physical row words their
orbit dependence cancels under the exact fermion change of variables.
For arbitrary external row coefficients keep their transformed orbit
dependence and its Haar integral: the scalar reference is independent
of these variables, but the source polynomial need not be. Their
probability-Haar integration contracts the same coefficient norm and
does not delete a source coefficient. Source atoms depending on such
orbit variables are expanded with their actual finite supports and a
sufficiently small positive original-source radius. Unlike the retained
reference quadratic, they are not pulled out of that orbit integral.

The three input proofs used here are
`GUARDED_CHUNK_NETWORK_EXPANSION.md`,
`EXACT_FIRST_COMPACT_REAL_COEFFICIENT_GAS.md`, and
`REAL_COARSE_JETS_OF_COMPACT_COEFFICIENT_GAS.md` at the supplier pin.
Their previously unprovided intrinsic relative-fill premise is supplied
by [the intrinsic hard-fiber geometry proof](intrinsic_hard_fiber_geometry.md).
This additional proof must receive its own distinct review; the earlier
flat-toron neighborhood theorem alone did not justify an arbitrary
small-plaquette coarse domain.
Their hypotheses and proofs are applied on the intrinsic real coarse
domain with plaquette cap `theta(B) <= theta_0/2`, the same bounded
nonnegative mass interval, and `0 < g <= g_0`.
All coarse derivatives are real derivatives of the actual compact integral.
No analytic continuation of the smooth physical collar is assumed.

The first proof supplies genuine finite-dependency network atoms for the
full lifted determinant and all three blocks in (1). The second integrates
the entire compact gauge fiber, including its rough part, in one positive
connected-support and all-Grassmann-degree radius. The third supplies
every prescribed finite order of rooted real coarse jets in that same
all-degree algebra, after the stated finite radius reduction.

The extension below gives an explicit open domain of additional complete
interactions and a bound uniform in the label of the integration step.
It does not assert that a preceding actual output satisfies the domain.
That is the separate C15 output-membership obligation.

## 2. A quantitative domain that includes the actual first input

Fix a finite desired coarse-jet order `k`. Make the finite choices of
chunk lengths, whitening polynomial, good threshold and support reserves
in the three supplier proofs. They are chosen once for the declared
parameter interval, not for a volume or a step label. In the suppliers'
existing even Grassmann coefficient algebra, use their support weight
`exp[(s+2a)|X|]`, with `s,a>0`, and retain all physical row weights.
By reducing `g_0` and the unused reserve in those proofs, take the
unmarked primitive budget to be at most `a/16` and its at-most-`k`
marked budget at most `a/8`. This follows from the actual selection
order in Section 4 of the real-gas proof: long tails and rough animals
are selected before `g_0`, and the residual quadratic has an
exponentially small whitening error. The marked radius is reduced
only after the strictly smaller unmarked budget has been fixed.

Allow an additional exact even interaction in the *gauge-integration
input*, written as a sum of connected finite-dependency atoms `I_X`.
The scalar coefficient is real on real fields; gauge covariance and
the original source/thermal transformation law are required. All
fermion and source degrees are allowed. Its domain is the explicit
condition

\[
 \sup_x\sum_{X\ni x} e^{(s+2a)|X|}
       \|\exp(I_X)-1\|_{\le k,\rho}\ \le\ \frac a{16}.          \tag{2}
\]

Here the norm is precisely the supplier's coefficient norm, with its
finite real coarse-jet decoration through order `k` and the chosen
bookkeeping radius `rho`. Coarse-jet attachment paths count in the
weight and in rooted estimates but do not create fictitious Gaussian
variables or alter actual compatibility. The definitions and proof of
that distinction are in Sections 2--4 of the real-jet supplier.
The supremum for a local atom is over its declared real extended local
tuples. Original collar factors remain in the integral and kill every
forbidden global tuple.

Condition (2) is a testable sufficient input condition, not a claim about
the size of an unspecified effective action. It includes the original
first input `I_X=0`. It also includes genuinely nonquadratic, source-
dependent and gauge-dependent perturbations. A sufficient simpler
condition is the same weighted sum of the marked norms of `I_X`, bounded
by `a/(16e)`, with each such norm at most one: submultiplicativity gives
`||exp(I_X)-1|| <= exp(||I_X||)-1 <= e ||I_X||`.

For an input obtained from a preceding physical step, its Gaussian
reference is the *actual* inherited quadratic, its scalar is the actual
inherited scalar, and its remaining atoms must satisfy (2) after the
stated exact split. It is not replaced by a newly evaluated bare overlap
matrix. The uniform class additionally requires the same positive-cut,
network, stationary-center and fixed-jet bounds used in the supplier
proofs. This clause states the analytic input hypotheses explicitly;
the present result does not prove them for subsequent physical outputs.

## 3. Exact integration and uniform contraction of the primitive reserve

In the exact factor representation multiply by

\[
 \prod_X e^{I_X}=\prod_X\{1+(e^{I_X}-1)\}.                   \tag{3}
\]

At first take finitely many labels and work in the complete finite
exterior algebra. Equation (3) is an exact algebraic identity because
all displayed interaction atoms are even. No sign is discarded from a
coefficient. Expand these additional factors globally, as for the
original long network factors. They are not placed inside logarithms
of a vanishing collar and are not used to change a good/bad indicator.
Their sup norm can be taken outside any exact rough integral. Thus the
simultaneous Gaussian precision margin and the exact retained-source
rough estimate in the original proof are unchanged.

A selected additional factor has its own actual functional support.
Group it with all selected original factors whose supports intersect.
Disjoint connected groups remain independent under the normalized
product good Gaussian measure. Each integrated group is exactly its
joined Grassmann-valued polymer. Unpacking its labels recovers (3) and
the original bad-set expansion, including every original Haar and
collar factor. This proves the exact representation before a bound.

The combined primitive majorant is at most `a/8` without marks and
`3a/16` with the prescribed marks, strictly below the supplier's
`a/4` criterion. To spell out the tree bound, if all possible child
trees attached at a site have total rooted weight at most `a`, then
the children of a parent supported on `X` cost at most `exp(a|X|)`.
Consequently one iteration of the nonnegative tree majorant is bounded
by

\[
 \sup_x\sum_{X\ni x}w_X e^{(s+a)|X|} e^{a|X|}
 \le \frac{3a}{16}<a .                                      \tag{4}
\]

Iteration from zero gives the convergent bound. The union support
weight is no greater than the product of the parent weights. The
connected graph logarithm is then bounded by its spanning trees,
with the usual factorial from labeled children retained, exactly as
proved by the finite Kruskal-tree partition in the real-gas supplier.
Every root, coarse mark, source tag, spin and color coordinate is
counted in the same coefficient norm.

The strict inequalities allow limits of the finite label truncations.
They also allow termwise real derivatives through order `k` by the
marked estimates. There is one positive output support exponent and
one positive retained/source coefficient radius for the complete
output, independent of the number of cells and of a step label.
All scalar and nonquadratic terms are kept. Setting sources to zero
only reads the scalar coefficient; it does not replace the density.

The scalar logarithm uses the actual positive real branch for the
physical input. With sources restored, the whole logarithm is the
same scalar branch plus its exact finite nilpotent extension.
For an arbitrary permitted small complex perturbation, if one is
considered mathematically, the cluster branch fixes the continuation;
this optional extension is not needed for the physical statement.

## 4. Why the statement is uniform in a step label

At spacing `a_j`, write each step in its actual dimensionless lattice
coordinates and use the physical mean `Q lambda/sqrt(3)` and exact
normalization of the existing block. A current cell still contains
81 sites, the same forest and ordered Haar solve. The constants in
(2)--(4) refer to its dimensionless input bounds, support weights and
physical row radii. None contains `j` or the number of current cells.
Thus every actual input that meets the stated bounds receives the
same estimate, at every step.

This is the standard distinction between a uniform one-step theorem
on a specified domain and an induction showing that successive
outputs stay in it. The latter is not asserted. In particular the
all-depth fixed-history lift theorem requires its own scale-matched
curvature assumption; its fine-endpoint counting loss is not erased
by changing units here. If it is used to verify an incoming input,
all its coarse/fine conversions must be included in (2) and in the
uniform input bounds. No fixed-history theorem is substituted for
dynamical gauge integration.

## 5. Claimed scope under the frozen C11 clauses

The actual good regions, stationary charts, hard gauge products and
full original compact complement are those proved in the three
suppliers. Equations (2)--(4) add a genuine complete interacting input
domain with uniform integration constants and finite real-jet control.
Nonlinear reconstruction, full lifted determinant and all mixed and
saturated source coefficients occur in the same exact integral.

This supplies a candidate full C11 one-step theorem at its declared
input scope. It is not a theorem of C15 reentry, C16 physical running,
C17 arbitrary-depth admission, C18 normalized physical vacuum ratios,
or reflection positivity. A distinct reviewer must assess the full
supplier chain; checking the elementary algebra in (3)--(4) alone
does not certify the analytic input proofs.
