# Joint microscopic Wilson sources across the real spin seams

On the cubic Wilson torus with $\beta=4\log N/K$ at fixed $K>0$ and an arbitrary real $m_N\to0$, let $Z_s(F)$ be the original unnormalized oriented integral of a local observable $F$ in any real spin structure $s$. Write $Z_s=Z_s(1)$ and $Z_{\rm A}$ for the all-antiperiodic partition. Take the same fixed finite rooted gluino–curvature insertion as in [the full all-antiperiodic microscopic theorem](critical_mass_signed_local_wick.md); denote its massless Wilson–Maxwell value on $\mathbb Z^4$ by $w(F)$. Then all sixteen seams simultaneously satisfy

$$
        \frac{Z_s(F)-Z_s w(F)}{Z_{\rm A}}\longrightarrow0 .           \tag{1}
$$

This includes the original one-antiperiodic physical thermal seam with its unmodified mass, all complementary minors, and both kinds of local clover. In particular if $\liminf_N Z_s/Z_{\rm A}>0$, division recovers the full signed microscopic Wick–Maxwell limit in that seam's own vacuum. Equation (1) holds without assuming this vacuum-ratio lower. For a nontrivial seam $0<Z_s\le Z_{\rm A}$ at large $N$ since it is an ordinary thermal trace in at least one direction. The completely periodic vacuum can instead have either sign or vanish.

**The periodic closure in a reflected direction.** Use the same disjoint cuts and original even open kernel as in [four-axis reflection](critical_mass_all_ap_reflection.md). If direction $j$ is periodic, closing its Fock path uses the unitary $(-1)^F$ which acts by $+1$ on even states and $-1$ on odd ones. Place its seam at the reflection cut, outside the marked half, using the ordinary site-spin change of variables. All remaining spatial seam signs stay fixed. With $s'$ denoting $s$ with direction $j$ antiperiodic, Hilbert–Schmidt Cauchy–Schwarz gives

$$
 |Z_s(B)|^2\le Z_{s'}((\Theta B)B) Z_{s'},                          \tag{2}
$$

for every possibly complex even local word $B$ on the half, with its original bounded gauge coefficients. Indeed the trace is the Hilbert–Schmidt pairing of the marked and empty half kernels with a parity unitary multiplying at a boundary. Its two squared norms are exactly the ordinary closures for the mark with its physical reflection and for two empty halves. This also holds if the other boundary is an unmarked site plane, since parity commutes with both positive cut factors. When $j$ was already antiperiodic, (2) is the ordinary positive-trace inequality with $s'=s$. Taking the empty mark gives $|Z_s|\le Z_{s'}$; iterating over periodic directions bounds all these empty partitions by $Z_{\rm A}$. Gauge averaging the whole even word before the cuts allows the same field-dependent row products and common root contractions used in the local theorem.

Normalize (2) by $Z_{\rm A}^2$. The empty factor $Z_{s'}/Z_{\rm A}$ is at most one; each double replaces the newly reflected direction by its ordinary antiperiodic closure. Pack $J$ disjoint copies of a box of side $L$ by the four-axis doubling proof, reflecting at least once in every direction. For the scalar or even-source box insertion,

$$
   |Z_s(B)/Z_{\rm A}|^J\le
        Z_{\rm A}\!\left(\prod_{\nu\;\mathrm{copies}} B_\nu\right)/Z_{\rm A},
       \qquad J L^4\ge N^4/16 .                                     \tag{3}
$$

Here the numerator on the right denotes the all-antiperiodic integral of the fully reflected word, including the original graded order. In each doubling the marked interval is open, so the newly inserted boundary spin sign does not change any internal link or row. This formula includes disconnected sets of marked variables inside the box and odd lattice periods.

**Recovering the local limits.** Applying (3) to the Hahn sign of the local gauge marginal, the local even row products and the exponential internal gauge energy gives the same untilted and fixed-box tilted upper bounds as for the all-antiperiodic signed marginal, with $Z_{\rm A}$ now below every integral. For a contractive gauge test, the variation bound tends to one as an upper bound at fixed box side. For $2q$ residual rows the optimized bound in the iterated limit is $C_q L^{8q/5}$. All estimates on the fully reflected right side are literally those in [the local signed variation proof](critical_mass_signed_local_variation.md) and its weighted extension in the cited Wick theorem.

For a bounded local curvature test use the same real reflection-symmetrized block average around its Maxwell mean. The individual coordinate reflections and translations preserve each seam; symmetrization includes the pullback of paths and the harmless seam-frame change. In the two one-sided marked box tests in (3), a fully marked array again forces a fixed deviation of the four-dimensional pure spatial-temporal translation average. Its absolute all-antiperiodic numerator is exponentially small in volume; the same proof on arbitrary periods covers a fraction $1-O(1/L)$ as the intermediate box size grows. The unmarked part is bounded by the deviation tolerance times the above local variation bound. Therefore the physical unnormalized deviation $Z_s(f)-Z_s\mathbb E_{\rm Maxwell}f$, divided by $Z_{\rm A}$, tends to zero. This subtraction uses the total mass $Z_s/Z_{\rm A}$ of this signed marginal.

Finally insert the [compact free columns and even-subset Pfaffian identity](critical_mass_signed_local_wick.md) on the contractible marked patch, moving spin seams outside it. The same good-event residual norms $C R^{-2}+o_N(1)$, weighted tails at fixed $R$ and root bound $C_q R^{8q/5}$ make every nonempty residual term tend to zero after $R\to\infty$. The prepared empty-subset term is its free constant times the preceding curvature limit multiplied by $Z_s/Z_{\rm A}$. Its final truncation error is uniform because $|Z_s|/Z_{\rm A}\le1$. The tilted fixed-box estimate extends to every continuous polynomial-growth curvature test by uniform integrability. This proves (1), also where the original oriented periodic partition is zero. The physical thermal normalization at an unrestricted matched mass still requires control of its ratio to the all-antiperiodic partition.
