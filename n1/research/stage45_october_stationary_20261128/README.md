# An all-degree compact conditional step for the actual October kernel

This is a C15 follow-up to [PR 184][previous] for [Issue 119][issue] and [Stage 45][stage]. Use the same exact tagged October gauge kernel, full bare Wilson–Majorana lift with its centered fermion pin, and thermal seam. The base gauge proof is the [fixed-curvature stationary construction](october_stationary_covariance.md). It supplies a real stationary fine field on a fixed small intrinsic coarse-curvature rectangle, independent of \(g\), and complete fine conditional moments and pair covariance there.

The [one-copy expansion](october_tagged_one_copy.md) integrates every fine configuration and tag on this domain. The exact normalized conditional logarithm has a volume-uniform connected absolute coefficient bound at retained radius two, a fixed positive original-source radius, and a simultaneous coarse Taylor radius proportional to \(g\) about each fixed admitted real background. The logarithm before source normalization includes the exact stationary and coarse-noise factors. The proof below also gives a fixed-radius local Taylor statement for the stationary field and its Gaussian scalar contribution.

The result here concerns the dependence of this stationary map on the actual retained links. Let \(V\) be any fixed real coarse array in that rectangle, including arbitrary holonomies. Use right complex Pauli perturbations \(V_E\exp(i\zeta_E\cdot\sigma/2)\). The lattice volume and admissible real baseline do not enter the radii. There are \(r,a,C>0\) such that the stationary nonforest Pauli coordinates \(v_i(\zeta)\) have an exact expansion into connected atoms,
\[
 v_i(\zeta)=\sum_{Y\ni i}\sum_\alpha v_{i,Y;\alpha}(V)\,\zeta^\alpha,
 \qquad
 \sup_i\sum_{Y\ni i} e^{a|Y|}\sum_\alpha
        |v_{i,Y;\alpha}(V)|r^{|\alpha|}\le C.
 \tag{1}
\]
The supports contain the fine anchor and every perturbed coarse edge used by the monomial. A coarse edge is embedded by its straight three-link path. Coefficients of each atom depend only on the real baseline links of the same enlarged support. At a smaller \(a\), the norm with a sum over all output anchors for a fixed root is also uniformly bounded. The holomorphic changes in the complete stationary scalar energy and in the gauge Hessian's Gaussian log determinant have the same connected absolute Taylor locality. This is a local analytic chart about each admitted baseline. The one-copy argument treats the full integrated bare output with its own shrinking coarse Taylor radius.

## A calculus of connected supports

Let a supported coefficient norm mean the sum of the absolute values of all Taylor coefficients at a fixed radius per variable. For a field with output at \(i\), sum these norms over single declared connected supports \(Y\) containing \(i\), weighted by \(e^{a|Y|}\), then take the sup over output sites. Include the real baseline argument with its sup separately for each atom. For a matrix require the analogous sum over its input endpoint at a fixed output, and the transposed row bound when needed. For a scalar take the rooted sum over all supports containing a specified site.

If a field atom is inserted at a variable \(u_j\) of another atom, the two supports meet at \(j\). Their connected union has cardinality at most the sum of the cardinalities. The same rule applies to matrix multiplication at an intermediate endpoint. Thus the weighted row norm is submultiplicative, and inserting fields with row norm at most \(s\) into an input power series at field radius \(s\) cannot increase its coefficient majorant. When one factor is differentiated or changed, telescoping the product gives the usual majorant derivative, with a factor equal to the number of insertions; a radius reduction pays it. These rules use the sums of absolute coefficients before taking the sup over baseline links. Coefficients assigned to the same support can be added; absolute summability and the finite-volume coefficient space give completeness for each volume. All bounds below are uniform on this family of spaces.

Positive linear operators with local entries have a connected inverse in this norm. Here is the particular proof needed twice below. For a uniformly positive finite-range real matrix \(H\), choose \(L_H\) with the spectra of \(S=I-H/L_H\) in \([0,q]\) for some \(q<1\). Its \(n\)-th power has norm at most \(q^n\); each entry is localized to a box of radius \(O(n)\) with \(O((1+n)^4)\) possible column endpoints per row. Assign each entry its complete box, including any finite support used by the original entries. If \(H\) depends holomorphically on input variables and stays close in operator norm to its real base, use the same argument with a slightly larger \(q<1\) throughout a fixed simultaneous sup tube. Choose a fixed \(n_0\) large enough to make the sum of the endpoint suprema \(C(1+n_0)^4q^{n_0}\) small. In this single fixed-size box, shrink the support exponent and Taylor radius. Cauchy's per-component bounds on the simultaneous tube then give a total coefficient inflation bounded by \(2\), since the box has a fixed finite number of variables. The row norm of \(S^{n_0}\) is less than \(1/2\). Expand the full exact inverse using
\[
 H^{-1}=L_H^{-1}(I+S+\cdots+S^{n_0-1})\sum_{k\ge0}(S^{n_0})^k .
\]
Products concatenate connected boxes. This proves the claimed locality, retaining the actual real baseline dependence inside the declared supports. It also applies to a uniformly accretive finite-range complex matrix \(M\) with \(\|M\|\le B\), \(\operatorname{Re}M\succeq\gamma I\). Taking \(L_M>B^2/\gamma\) gives \(\|I-M/L_M\|<1\), and all subsequent estimates are the same. This is the fixed-power grouping of [the existing compact atom construction][atoms].

## Uniform local holomorphy of the actual inputs

In the chosen tree gauge each nonforest fine link has the form
\[
 U_l(u,\zeta)=E\bigl(V\exp(i\zeta\cdot\sigma/2)\bigr)_l
                       \exp(iu_l\cdot\sigma/2).
\]
An occurrence of a retained variable in \(E\) is supported on its three-link path. Each smooth gauge cost has a fixed patch. To see volume-independent complex neighborhoods for its frame, first flatten the real embedded field on an ordered tree of the patch, keeping this gauge fixed when taking complex perturbations. The remaining real links differ from identity by \(O(\delta)\) by the bounded word-fill estimate. The anchored smooth frame solves finitely many analytic equations with an invertible real linearization at the identity. The implicit function theorem on this fixed patch gives a common complex neighborhood. The polar branch is the local quaternion vector divided by its nonzero holomorphic square root. Inverses in the unitary price, connectors and return to the original frame are taken algebraically. These expressions agree with the actual minimizing and best branches on the real neighborhood. The tree gauge depends only on the baseline links in the patch, so arbitrary distant holonomy does not change the neighborhood. Repeated occurrences of a variable in a periodic cover patch have uniformly bounded multiplicity.

For the fermion let \(M=D_W+a_f Q^\dagger Q\) be the actual centered pinned one-block matrix, with \(a_f\) the fixed fermion pin parameter. In the complex chart \(Q^\dagger\) is continued by reversed paths with inverse adjoint transports and transposed constant weights. At real arguments the uniform centered pin bound makes \(M\) strictly accretive on the given fixed mass interval. Its finite range and the uniform bound on each patch derivative give
\[
 \|M(u,\zeta)-M(0,0)\|\le C(\|u\|_\infty+\|\zeta\|_\infty).
\]
It remains uniformly accretive on the common simultaneous complex tube. The normalized real positive complete lift has logarithm \(F=\tfrac12\operatorname{Tr}\Log M\) up to a constant with no link dependence. To continue \(F\), choose \(L_M\) as above and use the absolute grouped-power expansion of \(-\tfrac12\sum_{n\ge1}\operatorname{Tr}(I-M/L_M)^n/n\), with the link-independent scalar included in the normalization. Assign each closed product to its diagonal endpoint and sum that endpoint at a slightly smaller support exponent. The row estimates for the grouped blocks and the summable block powers then give an absolute rooted atom norm for \(F\) with volume-independent radii. Differentiation at a specified \(u_i\) restricts to atoms containing \(i\). Shrinking the radius pays each derivative, for example by bounding \(n2^{-n}\) for a first derivative. This gives a uniform field majorant for \(F'_u\) and its Lipschitz bound under substitution.

## Contraction in the connected Taylor norm

Set \(H_0=G''_{uu}(0,0;V)\), retaining its true real baseline dependence. The fixed-curvature Hessian proof gives a uniform positive spectral interval. This is a finite-range real matrix with finite-patch entries, whose connected inverse is furnished by the grouped-power argument. Each local gradient contribution of \(G\) at the real embedded field is \(O(\delta)\) because each associated cost defect is \(O(\delta)\). Local Cauchy estimates on the fixed patches give bounds \(O(r)\) for the positive-degree-\(\zeta\) part of this gradient and for \(G''_{uu}(0,\zeta)-H_0\) in the corresponding atom norms at radius \(r\).

Let \(R(v,\zeta)=G'_u(v,\zeta)-G'_u(0,\zeta)-G''_{uu}(0,\zeta)v\). The stationary equation is the fixed point
\[
 v=-H_0^{-1}\bigl[G'_u(0,\zeta)
       +(G''_{uu}(0,\zeta)-H_0)v+R(v,\zeta)-g^2 F'_u(v,\zeta)\bigr].
\]
On a ball of field row norm \(b\) within the fixed input radii, \(R\) has norm at most \(Cb^2\) and Lipschitz constant at most \(Cb\), by the absolute Taylor majorant. The \(F'_u\) term has a fixed bound and Lipschitz constant. The displayed map has value \(O(\delta_*+r+g^2)\) at zero and Lipschitz constant at most \(C(r+b+g^2)\). Take \(b=C_0(\delta_*+r+g^2)\) with a fixed sufficiently large \(C_0\), and then sufficiently small \(\delta_*,r,g_*\). The Picard iteration from zero stays in this ball and converges in the connected atom norm, giving (1). For real perturbations in the admitted domain, evaluation gives the unique small real-chart stationary solution by the same local contraction. The equations coincide with the actual smooth branch. Each coefficient at each Picard stage is a function only of the recorded baseline links. Addition within a support and the norm-convergent limit preserve that property.

For a specified root \(x\), an atom with anchor \(i\) containing \(x\) has at least \(d(i,x)+1\) vertices. At a smaller positive exponent \(a'<a\), the rooted bound follows by summing \(C e^{-(a-a')d(i,x)}\) over \(i\). Periodic four-dimensional boxes have a uniform polynomial distance-shell bound. In particular the response of the stationary coordinate at \(i\) to a variation at a retained link \(E\) decays exponentially in the distance from \(i\) to its three-link path, with all derivatives controlled by the absolute series.

## Stationary scalar and Gaussian contributions

Substituting this field into \(G-g^2F\) preserves connected support, the absolute norm, and baseline locality. To bound placement at an arbitrary root, first anchor each original scalar atom at a vertex of its support and then use the smaller-exponent argument after the substitution. Subtracting the value at \(\zeta=0\) removes the constant terms. Its norm at radius \(s<r\) is bounded by \(C s/r\), by coefficientwise scaling of all positive degrees.

Let \(H(\zeta)=G''_{uu}(v(\zeta),\zeta)\), the gauge Hessian about the actual stationary field. Its row and transposed row atom norms follow from the same scalar atoms, with both endpoints in the support. At real \(\zeta=0\), \(H(0)>0\). Its entries may depend on distant baseline links through \(v(0)\). The separate inverse construction is
\[
 H(0)^{-1}=[I+H_0^{-1}(H(0)-H_0)]^{-1}H_0^{-1}.
\]
Here \(H(0)-H_0\) has atom row norm \(O(\delta_*+g^2)\). The fixed point at \(\zeta=0\) satisfies the same contraction with \(r=0\), and the local Hessian majorant is Lipschitz there. For sufficiently small \(\delta_*,g_*\), the new inverse is an absolute Neumann series with connected atoms, preserving real baseline locality. The transposed row bound follows by writing the same estimates for the products in reverse order. The difference \(H(\zeta)-H(0)\) has norm \(O(s/r)\) at radius \(s<r\). At sufficiently small \(s\), put \(A=H(0)^{-1}[H(\zeta)-H(0)]\), with row and transposed row norms less than \(1/2\). The Gaussian log determinant change is exactly
\[
 \log\det H(\zeta)-\log\det H(0)
       =\sum_{n\ge1}\frac{(-1)^{n-1}}{n}\operatorname{Tr}A^n .
\]
Assign each closed product to its diagonal endpoint for a row bound, and use the smaller-exponent sum for a rooted bound. The branch is fixed by continuation from zero.

## Scope, review and replay

The fixed-curvature covariance and all-degree source estimates integrate every fine compact field and all tags, at each admitted retained real background. The stationary response theorem also controls local dependence on the real baseline links. For the fully integrated output its connected supports control perturbations about that fixed baseline, with coarse Taylor radius \(c_\zeta g\). The complete coarse normalizer keeps the stationary tilt and other external scalars. A signed physical normalizer on the critical trajectory and admission of the actual output to the next interacting input remain open. The canonical score is 40/100.

Human operator \(\texttt{liukn-thp}\). Analysis and write-up by OpenAI Codex. A separate OpenAI Codex research agent derived the tagged one-copy construction and exact finite fixture. The stationary relative-geometry argument, the complex chart, the good/bad normalization and the linear-in-\(g\) coarse radius were cross-checked across the two AI agents. This review concerns the analytic argument and its scope.

Run `python3 -I -B verify_tagged_one_copy.py` from this directory for exact rational checks of 64 bad-set partitions, 4,096 tagged products, including 3,367 zero site weights, and 90 joint coefficients with two commuting marks and six odd coordinates. From [PR 184][previous] the three rerun commands were `python3 -I -B verify_october_curved.py`, `python3 -I -B verify_october_identity.py` and `python3 -I -B verify_october_fixed_degrees.py`. They checked 47,142 exact staircase fine plaquettes, 800 exact hidden-tag deletion cases and 254 ordered Grassmann coefficients. These finite fixtures exercise the stated identities. The volume-uniform estimates follow from the written proofs.

[previous]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/184
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/119
[stage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72
[atoms]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/compact/global_compact_inverse_logarithm.md
