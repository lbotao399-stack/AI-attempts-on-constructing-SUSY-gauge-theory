# Error from reducing all slots on one array

Fix \(N=K(m,n)\), \(d=p(m)>0\), \(a=d/N\). All norms of integrated densities below use the same coupling and cutoff. The denominator is the lattice integral of the unit observable. A slot is an occurrence in the ordered list. Equal labels in different slots stay distinct.

## 1. Finite polynomials

For [`costs q B A`](TargetThinPolynomials/Budget.lean) choose once and for all a finite list of monomials \(P_i\) of lengths at most \(q\), with nonnegative caps \(b_i\) of sum at most \(B\). At each field \(U\) the observable expands as
\[
 A(U)=\sum_i u_i(U)\,\mathrm{word}(P_i), \qquad |u_i(U)|\le b_i .
\]
The coefficient witnesses need no separate measurable selection. Pointwise absolute estimates eliminate them before integration. For addition take disjoint union, maximum degree and sum of caps. For multiplication take the product index, concatenate without reordering, add degrees and multiply caps. Scalars cost their absolute values. Entries of SU(2) links and lattice sign changes have norm at most one. Thus [adjoin induction](TargetThinPolynomials/Original.lean) gives uniform degree and cost for each fixed bare polynomial at all sites on all grids.

The actual oriented and clover field strengths cost at most three at degree one. A bilinear costs at most twelve at degree two. For a physical linear combination \(u\) take degree two and cost
\[
  \sum_k \left|\sum_l u_l Z_{lk}\right| b_k,
 \qquad b_{\rm bilinear}=12,\quad b_{\rm strength}=3.
\]
This uses the [original row identity](TargetThinPolynomials/Target.lean) before absolute values. The [finite-frame estimate](TargetThinPolynomials/Framed.lean) adds the bare and physical contributions.

## 2. Choices of sites

Expand the product of the original smeared fields and that of their [representatives](../target_thin_annihilator_20270102/PROOF.md) using exactly the same finite sampling weights. A sample consists of a site and a parity arm. For arm \(b\) at site \(x\) the weight is \(a^4\) times the corresponding wrapped test value at the physical site. The two arms preserve the degree, cost and reach, by parity of the action on monomials. At a nonzero weight there exists a live translate in the support. Hence [physical separation](TargetThinPolynomials/SiteGeometry.lean) by \(\delta\) and
\[
 2a(2t+r)\le\delta,\qquad r>0
\]
give the required pairwise clearance on the torus. Terms with a vanishing weight need no separation assertion. The [finite expansion](TargetThinPolynomials/FullSum.lean) fixes already chosen factors on the left and inducts on the remaining slots. This retains the word order and charges only live choices.

Write \(q\) for the sum of the degree bounds, \(A\) for the product of the coefficient caps, \(M=|w|\,12(2t+1)^4\), and \(L(w)\) for the product of the absolute weight sums. Require reach \(t\) in every slot and a bound \(B|Z_{\rm vac}|\) on the centered variation through order \(q+M\), with \(B\ge0\). Under \(M^2\,\mathrm{penalty}(r)\le1\), [`smeared`](TargetThinPolynomials/Smeared.lean) bounds the difference by
\[
  602\,L(w)\, A\,2^{\lfloor q/2\rfloor}\,B\,M^2 e^{-\mathrm{rate}\,r}.
\]
The centered estimate is inside the absolute integral. It accounts for all deleted interactions of marked slots, including the terms that would survive if one replaced a single slot first and then treated its representative as local.

## 3. Total loading of a Schwartz test

Let \(D(f)\) be \(2^5\) times the supremum of the Schwartz seminorms indexed by the lower rectangle through \((5,0)\). The two arms partition the absolute winding bound. Map each site and winding to its integer lift \(z\) using the minimum-absolute representatives plus \(N\) times the winding. This map is injective. The physical norm dominates \(a j\) for \(j=\max_\mu |z_\mu|\). Thus the contribution per lift is bounded by \(D(f)a^4/(1+aj)^5\).

The [cube count](TargetThinPolynomials/Shell.lean) gives one origin and at most \(80j^3\) points on each shell \(j\ge1\), since \((2j+1)^4-(2j-1)^4=64j^3+16j\). Use
\[
 \frac{80j^3 a^4}{(1+aj)^5}
 \le 80\left(\frac1{1+a(j-1)}-\frac1{1+aj}\right).
\]
This gives a uniform bound for finite sets of lifts, then the same bound for the positive infinite sum. The [result for both arms together](TargetThinPolynomials/UniformLoad.lean) is \((80+a^4)D(f)\). When \(a\le1\), \(L(w)\le\prod_{e\in w}81D(e.2)\).

## 4. Passage to fixed-period tests

The finite-dimensional space in `localSpan` admits enough scalar observations obtained by evaluation at one gauge configuration followed by a linear functional on the gluino algebra. Their common annihilator is zero. In finite dimension this proves that they span the dual. In particular [each coordinate](TargetThinPolynomials/Evaluation.lean) uses only a fixed finite combination of observations. Slow growth of each fixed observation is therefore enough for slow cost in the chosen bare dictionary. The same holds for the physical rows by slow growth of the finitely many entries of the fit. The elementary closure proofs distribute an arbitrary positive exponent among finitely many factors and absorb constants using \(N\to\infty\).

Fix a word. The support argument supplies a single lower radius \(t_0\), and the dictionary supplies \(q\), before choosing the gap. Fix \(t\ge t_0\). Choose \(0<\xi<\delta\) with \(\theta<\mathrm{rate}\,\xi/(2d)\) and take \(r=\lceil\xi N/(2d)\rceil\). The ceiling and the fixed radii fit inside the unused gap eventually. The smallness condition follows because \(M\) is now fixed. The strict exponent margin absorbs all slow factors. This proves [`contact`](TargetThinPolynomials/Contact.lean). A positive \(\theta\) gives a null difference.

For [the two equivalences](TargetThinPolynomials/Replace.lean) apply that null difference at each sufficiently large fixed radius. In the reverse implication choose one radius at which the projected statement and the comparison both hold for the given word and period. Composition with the original cofinal cutoff subsequence preserves convergence. No new subsequence is selected. These equivalences leave the boundedness and limit questions for the reduced measurements open.
