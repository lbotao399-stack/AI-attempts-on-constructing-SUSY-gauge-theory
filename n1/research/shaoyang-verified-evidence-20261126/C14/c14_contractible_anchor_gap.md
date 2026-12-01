# C14: contractible-loop anchors give a deterministic covariant gap

This is a restricted geometric reduction for the [joint weighted supplier](c14_joint_weighted_tail_supplier.md), not a tail estimate. It uses the exact scalar part of the original Wilson operator on periodic gauge links, with the same real central antiperiodic sign on temporal transport as the gluino. It does not change the Haar or Pfaffian weight.

Count one positive oriented link per lattice axis at each site and put $d_e=f(x)-T_e f(y)$, where $T_e$ is the original orthogonal adjoint transporter including its sign on the fermion seam. Then $2\langle f,Kf\rangle=\sum_e\|d_e\|^2$. Reversing an edge keeps its defect norm. At an anchor $a$, suppose a finite collection of simple loops of length at most $\ell$ has signed holonomies $H_j$ satisfying
$$
 \sum_j (I-H_j)^*(I-H_j)\succeq\alpha I_3,\qquad\alpha>0.
$$
The condition and its eigenvalues are gauge invariant. Telescoping parallel transport around the loops, then applying Cauchy–Schwarz, gives
$$
 \|f(a)\|^2\le \ell\alpha^{-1}\sum_j\sum_{e\in\text{loop }j}\|d_e\|^2.
$$

For each site $x$, choose a path of length at most $R$ to one such anchor $a(x)$. Define $c_{\rm path}$ as the maximum number of the chosen paths reading one underlying edge (with multiplicity), and $c_{\rm loop}$ as the maximum number of occurrences of one edge in the loop lists assigned to all sites (count an anchor's list once for each site using it). The path telescope and $(a+b)^2\le2a^2+2b^2$ give an all-section bound:
$$
 \|f\|^2
 \le 2\left(Rc_{\rm path}+\frac{\ell c_{\rm loop}}{\alpha}\right)\sum_e\|d_e\|^2,
\quad
 \lambda_{\min}(K)\ge
 \frac{1}{4(Rc_{\rm path}+\ell c_{\rm loop}/\alpha)} .
$$
The same bound holds for complex sections by complexification. No diagonal potential or positivity assumption about the Pfaffian is used.

For a useful variant, partition the lattice into disjoint rectangular cells with at most $S$ sites, use only links internal to each cell, and put one such anchor in every cell. Use simple paths and assume at most $k$ anchor-loop reads of any edge within a cell. Then $c_{\rm path}\le S$ and $c_{\rm loop}\le kS$ uniformly in the number of cells. The gap is at least $[4S(R+k\ell/\alpha)]^{-1}$. A single global anchor and a diameter bound alone pay $S=V$; this is generally too weak to exclude the relevant small modes. One nearly flat cell does not, conversely, imply a low mode.

## Correct use for the original weighted event

For fixed cell structure, radii and loop criteria with gap lower bound $\gamma$, $s\le u$ implies $\lambda_{\min}(K)\le u-\delta$. If $u-\delta<\gamma$, the low event is contained in failure of at least one cell anchor. Inserting this event inclusion *inside* the already established nonnegative measure $wP_+R_>\,dU/Z_-$ gives
$$
 W_N(u)\le Z_-^{-1}\int wP_+R_>\,\mathbf 1_{E_-}\mathbf1_{\{\text{at least one cell lacks an anchor}\}}\,dU.
$$
This offers a checkable geometric exclusion. It is not a bound on the weighted probability of the failed cells. For two noncommuting plaquettes with axes fixed away from collinearity but plaquette angles $\varepsilon$, the anchor parameter is only $O(\varepsilon^2)$; thus no order-one gap follows solely from the presence of noncommuting plaquettes. This condition may be especially ineffective near weak-coupling geometries. It does not identify failures with topology, or provide separate pressure control. An estimate on the right must still keep the sign-event and high attenuation or explicitly pay for dropping them.

## Exact compact-stencil control

The executable uses the actual $3^4$ lattice with the signed thermal seam. Put exactly two fundamental links equal to $\exp(\pi T_1)$ and $\exp(\pi T_2)$ in two disjoint contractible root plaquettes and all other links equal to identity. Their adjoints are integer rotations through $\pi$ around distinct color axes. The two loops give the exact anchor quadratic form $\operatorname{diag}(4,4,8)$. Explicit nonwrapping tree paths give the congestion and a positive rational gap via the displayed theorem. An aligned-axis control has degenerate anchor quadratic form; it is not a proof of a low eigenvalue. No gauge integral or finite field weight is evaluated.

Run: python3 -I -B c14_contractible_anchor_fixture.py.
