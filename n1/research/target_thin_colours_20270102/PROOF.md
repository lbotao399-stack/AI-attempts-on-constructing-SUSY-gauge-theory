# From distinct line sets to measured bilinear insertions

## 1. Which power of the field is read?

Write \(x=(v,\sigma)\) for a site with a chirality and \(i\in\{0,1,2\}\) for a colour. In the notation of [Product](../target_distinct_pair_contacts_20270101/TargetDistinctPairContacts/Product.lean) put
\[
    A_{xi}=\operatorname{letter}(x,i)-1,\qquad S_x=\sum_i A_{xi}.
\]
Each letter is the product of the two microscopic generators in the fixed source order. Moving a generator through this product takes two sign changes, including the case of a repeated generator. Consequently the \(A\)'s commute. A letter squares to zero, so that
\[
                      A_{xi}^2=-1-2A_{xi}.                         \tag{1}
\]
[Chirality](TargetThinColours/Chirality.lean) expands the two charge-projector matrices on the four spin coordinates. At each colour the uncentered summand is twice the oriented letter. The scalar subtraction in the physical bilinear is six, giving precisely \(2S_x\) for both chiralities. Thus the convention on signs and the factor of two are tested against `Paper.latticeField` itself.

Let \(r=(x_1,\ldots,x_j)\) be an ordered list of roots. Define
\[
   U(r)=\{u\in\{0,1,2\}^j : (x_i,u_i)_{i=1}^j\text{ are distinct}\},
   \qquad A(r)=\sum_{u\in U(r)}\prod_{i=1}^j A_{x_i u_i}.
\]
At one root let \(T_k\) be this expression for \(k\) copies. Then \(T_0=1\) and \(T_1=S\). In \(S T_k\), the new colour either extends the tuple or matches one of its \(k\) entries. At a match, (1) contributes \(-2T_k\) for this position and a negative sum with the matching colour removed. Each remaining tuple has \(3-(k-1)\) extensions to the removed position. Hence for \(k=1,2\),
\[
               T_{k+1}=(S+2k)T_k+k(4-k)T_{k-1}.
\]
This gives \(T_2=S^2+2S+3\) and \(T_3=S^3+6S^2+15S+12\). Above three the indexing set is empty. The Lean proofs compute these two steps by expansion in [Power](TargetThinColours/Power.lean) and use cardinality for [no_four](TargetThinColours/Uniform.lean). In particular the centered factors themselves need not be nilpotent. Simply multiplying the centered physical field \(k\) times would retain unwanted repeated colours.

If \(m_x=\#\{i:x_i=x\}\), restriction to those positions identifies \(U(r)\) with the product of the sets of injections of each fibre into the three colours. The inverse puts each colour back in its original position. Thus
\[
 D(r)=\#U(r)=\prod_x m_x!\binom3{m_x},\qquad
 A(r)=\prod_x T_{m_x}(S_x).                                         \tag{2}
\]
The product on the right may run over **any** nonrepeating list covering the roots of \(r\). Extraneous roots contribute the identity. [Fibres](TargetThinColours/Fibres.lean) counts the injections. [Index](TargetThinColours/Index.lean) reindexes the ordered positions, [Concatenate](TargetThinColours/Concatenate.lean) splits disjoint sets of roots, and [Ordered](TargetThinColours/Ordered.lean) proves (2) before integration. This is a formula for a single insertion, with no factorization of its expectation.

## 2. The two colour counts

Let \(d_r(U)\) be the original `nativeDensity` of \(A(r)\) divided by `vacuumZ`. Explicitly, it multiplies the Berezin integral with the ordered insertion by the full Wilson density at \(U\) and divides by the **integrated** massless vacuum. Write \(c_r=\int d_r(U)\,dU\) for product Haar measure on the same doubled gauge lattice. The [pointwise decomposition](TargetThinColours/Live.lean) is a sum of [nonnegative occupation atoms](../target_occupation_coefficients_20270101/TargetOccupationCoefficients/Location.lean) indexed by \(U(r)\). Each selected slot appears once. In particular
\[
                 c_r\ge0,\qquad \int |d_r(U)|\,dU=|c_r|.
\]
The cutoff hypothesis gives integrability. Zeros of the pointwise massless Pfaffian require no division.

There are two separate indices. The **internal** assignment \(u\) resolves the physical field in (2). An independent injection at each root specifies **which of the three source labels** receives each occurrence. The choice of external labels does not change the microscopic colour sum. This is the count used at [Positive §2](../overlap_adjoint_20261205/SharpResonance/positive.md). To count an unordered label subset using ordered lists, divide by \(j!\). Each subset has exactly \(j!\) orderings, including when some roots coincide, because their labels remain distinct. The two prices are therefore
\[
 a_j=\frac1{j!}\sum_{r}c_r,\qquad
 b_j=\frac1{j!}\sum_{r}D(r)c_r.                                     \tag{3}
\]
The first counts each ordered list of distinct microscopic slots once by splitting it into roots and colours. By [sum_roots](TargetThinColours/Singlet.lean) and the [ordered coefficient theorem](../target_thin_collisions_20270102/PROOF.md), \(a_j=[t^j]R(t)\) for the native centered polynomial. The second is [native_degree](TargetThinColours/Original.lean), expressed through the actual corrected fields and the **same** integral. Formula (3) is a vacuum computation. A further complete-line sum at a retained resolution requires its own evaluation.

## 3. Uniformity in degree and masks

Set \(g=\sqrt[3]{6}\). On a nonempty fibre the possible pairs \((m,D_m)\) are \((0,1),(1,3),(2,6),(3,6)\). Thus \(g^m\le D_m\le 3^m\). If any root has more than three occurrences then \(c_r=0\). Multiplying the local estimates and using (3) yields
\[
             g^j a_j \le b_j \le 3^j a_j \quad(j\ge0).              \tag{4}
\]
At multiplicity three any local lower dilation must satisfy \(g^3\le6\), and at one the upper dilation must be at least three. These are local optimality assertions. They make no claim about the best constants after integration. [Gain](TargetThinColours/Gain.lean), [Inflate](TargetThinColours/Inflate.lean) and [Radius](TargetThinColours/Radius.lean) also cover vanishing coefficients, including every order above the actual degree \(d\).

For every \(t\ge0\), set \(B(t)=\sum_{j=0}^d b_j t^j\). The centered matrix \(D+t(1-D)\) is the actual massive operator at the original opposite seam. The [numerator calculation](TargetThinColours/Physical.lean) retains the same orientation factor `massIntegral` as the vacuum. Hence the evaluation of the native polynomial is the real ratio \(R(t)\) at that same coupling and cutoff. Summing (4) proves
\[
                         R(gt)\le B(t)\le R(3t).                    \tag{5}
\]
The nonnegative polynomial comparison permits \(3t>1\). No inverse estimate for the massive operator at \(3t\) is being used.

For any family of measurable multipliers \(f_{jr}(U)\) with modulus at most one almost everywhere, form
\[
      H_f(U,t)=\sum_{j=0}^d\frac{t^j}{j!}
                           \sum_r D(r)f_{jr}(U)d_r(U).
\]
One common full-measure set suffices, since for fixed \(N\) the indices are countable. By [Masks](TargetThinColours/Masks.lean) its absolute value is bounded by the sum with \(|d_r|\) in place of \(f_{jr}d_r\). This [envelope](TargetThinColours/Envelope.lean) integrates to \(B(t)\). Pointwise nonnegativity realizes equality at \(f=1\), proving the [maximum](TargetThinColours/Optimal.lean). This argument uses the sign of the complete resolved density. It cannot justify taking absolute values before cancellations of terms in a different expansion.

## 4. Fixed-period consequence

With \(N=K(m,n)\to\infty\), call a sequence slow if for every \(\epsilon>0\) its norm is eventually at most \(e^{\epsilon N}\). If \(B(t_n)\) and \(1/t_n\) are slow at some eventual \(0<t_n\le1\), then \(R(t_n)\le B(t_n)\) by nonnegative coefficients. Conversely, a slow \(R(t_n)\) at such a radius with slow reciprocal gives slow \(B(t_n/3)\), and the new reciprocal costs a factor three. This proves [measured_iff](TargetThinColours/Witness.lean). On the selected geometric grid, [grid](TargetThinColours/Source.lean) also accepts a bounded labelled sum at the original radius \((p_m/N)^2 e^{-\sqrt{x_N}}\) under its explicit schedule hypotheses.

Using the integral of the envelope as the slow upper bound, [array](TargetThinColours/Array.lean) invokes the [one-mass comparison](../target_thin_pressure_20270102/TargetThinPressure/Whole.lean) with the original `IsBare` and observation data. For each separated word the projection threshold can depend on the word and period. For each sufficiently large fixed projection the cutoff limit is along the same cofinal subsequence and has the same prescribed value. The argument supplies neither the asserted interacting bound nor any new choice of physical trajectory.
