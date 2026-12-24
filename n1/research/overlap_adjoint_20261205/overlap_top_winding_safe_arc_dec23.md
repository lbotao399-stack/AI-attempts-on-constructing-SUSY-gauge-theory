# The safe arc under the unrestricted terminal law

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), overlap-adjoint-20261205, fixed-resolution C14 and C18. Li Botao, operator. OpenAI Codex GPT-6.2 Sol. Input main 306350220591d57f2f87ac6827f907ae271fb218, 23 December 2026.

Use the [December 16 physical normalization problem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cb7d6c68d83ecc5e92b9ce64de56eda02922084f/n1/research/overlap_adjoint_20261205/overlap_normalization_dec16.md), the November half overlap, positive adjoint Majorana exponent, original smooth collar, periodic spatial spin and antiperiodic temporal spin. Keep \(N=32b\), \(b=3^i\ge3\), \(\beta/\log N\) in a positive compact interval, \(A=N^3\), \(V=N^4\) and \(\ell=1+\log\beta\). Write \(P\) for the complete physical terminal-top probability at the **fixed original grid**. The matrix \(\mathcal A_{t_b}\) and its least singular value \(a_b\) never move with the spatial position at which the holonomy is read.

## A quantitative conditional winding estimate

For each spatial site \(x\), use the straight fundamental temporal winding \(W_x\), already covered qualitatively by [straight products (1)](overlap_straight_grid_dec22.md). Its conjugacy angle is independent of the axial basepoint of the winding. Let \(E\) be any measurable gauge event of positive \(P\)-probability and put \(P'=P(\,\cdot\mid E)\). For the comparison probability \(\mathbb P_m\) only, use the tiny homogeneous mass \(m=e^{-N^2}\) from [short slab (1)](overlap_short_slab_entropy_dec22.md). Write

$$
 h=\log\|dP/d\mathbb P_m\|_\infty+\log(1/P(E)).
$$

For \(\log(1/P(E))=o(A)\) the supplier (1) of the short-slab proof applies to \(P'\). The first likelihood term is \(o(A)\) for the original top law. The pure-reference second moment costs \(e^{CV\ell^{33}\beta^{-3/2}}\) even after dividing by \(P(E)^2\), since \(A=o(V\ell^{33}\beta^{-3/2})\). These estimates apply equally to events containing vacuum-null or saturated fields. Use equation (5) of [conditional information for slabs](overlap_spatial_information_dec22.md) at \(L=\lceil\beta\ell^2\rceil\). Without assuming invariance of \(P'\), its average over axial starts yields conditional relative entropy bounded by \(C[h+A\beta^{-1/8}\ell^{40}]\). The first line of short slab (3) also bounds \(\mathbb E_{P'}\sum_f(1-\operatorname{Tr}U_f/2)\le CV/\beta\): the sum is unchanged by the temporal translation and reversal used there.

There is one axial start at which the conditional entropy is at most \(4C[h+A\beta^{-1/8}\ell^{40}]\) and the expected sum of incident temporal deficits is at most \(C' AL/\beta\). Indeed each temporal face meets slab-internal bonds at at most \(2L\) starts, so the second bound holds on average, and fewer than half the starts can violate either bound after enlarging both average constants by four. At that start free time bonds on the parity of the spatial sites alternating with the time layer, as in straight products §3. The pure conditional is a product over the free bonds. The conditional chain rule, beginning with the other slab links, bounds the conditional relative entropy of the entire free array by the slab estimate. At a fixed exterior the sum over \(x\) of the divergences of the individual free line marginals is bounded by the divergence of the full array to the pure product. This follows by subtracting the nonnegative divergence to the product of the actual line marginals. Pinsker followed by Cauchy–Schwarz therefore bounds the mean variation cost of restoring one free line to the pure conditional by \(C\sqrt{h/A+\beta^{-1/8}\ell^{40}}\).

Under that pure conditional a bad bond requires some incident deficit bounded below by a positive fixed constant, by the trial-center argument of straight products §2. The bad-bond indicators use only the exterior. The mean fraction of roots with fewer than \(L/8\) good free bonds is at most \(C/\beta\), using the incident deficit bound and at least \((L-2)/2\) free bonds on every line. On the other roots use straight products (2) with all the interleaved exterior values held fixed. The class of a full winding is unaffected by basing all windings at the slab start. With \(dg\) probability Haar, the resulting statement in event-supremum variation is

$$
 \frac1A\sum_x
 \|P'(\operatorname{class}(W_x))-\operatorname{class}_*dg\|_{\rm TV}
 \le C\left[\sqrt{h/A+\beta^{-1/8}\ell^{40}}
             +\beta^{3/4}e^{-c L/\beta}+\beta^{-1}\right].       \tag{1}
$$

All probabilities on the left retain the same complete terminal weights. In particular, normalization of \(P\) in massless vacuum units was unnecessary. This is a quantitative conditional specialization of the earlier straight-product result, using the untrimmed slab entropy estimate and the full winding.

## Consequences for the physical gap

Fold the fundamental conjugacy angle \(\varphi\in[0,\pi]\) to \(\Theta_x=\pi-2\min(\varphi,\pi-\varphi)\), as in the saturated radial reference. Haar pushes forward to density proportional to \(\cos^2(\theta/2)\) and gives \(S=[\pi/3,2\pi/3]\) probability \(1/3\). Let \(x\) be uniform over spatial sites, independent of the links. This extra label merely averages the physical reading. In particular a field event such as \(a_b\le u\) has exactly the same probability with or without the label. Define \(e_b(E)\) to be the right hand side of (1). Then

$$
 P(\Theta_x\in S\mid E)\ge \tfrac13-e_b(E).                    \tag{2}
$$

At \(E\) the whole space this proves a fixed positive safe-arc probability under the unrestricted physical top law on translated readings. It uses neither the interacting radial error of [#787](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/787) nor a flat-density assertion. The two-loop reference remains a separate reference for the deterministic flat gap and prediction. The same conclusion applies conditioned on a low-quartet event with \(\log(1/P(E))=o(A)\); arc membership alone cannot cure that event.

There is a systematic radial mismatch for this translated reading. Equation (1) gives \(P(\Theta_x\in S)\le1/3+e_b(\text{whole space})\), whereas #787 certifies two-loop reference mass at least \(3/8\). Apply the weak radial identity of #787 at each root, on both open conjugacy halves using the lift with \(X\Theta_x=1\). Its test vanishes at the folded equator, so there is no additional boundary flux. Averaged over the independent roots, the signed radial pairing of #787 equals the difference of the two arc probabilities. It is at least \(1/24-e_b(\text{whole space})\) and hence at least \(1/48\) eventually. In original vacuum units it is at least \(Y/48\), with \(Y=\mathcal Z(t_b)/Q(t_b)\). Boundedness of that particular undivided pairing already requires a bound on \(Y\). This diagnoses a structural loss from insisting on a vanishing radial-loop remainder for a translated straight winding. It gives no corresponding lower bound for a designated root tied to the terminal grid. Equation (2) uses the actual Haar limit for the arc mass and keeps the flat spectral prediction as the remaining comparison.

Use the all-mode flat comparison \(a_b^{\rm fl}(\theta)>1/124\) on \(S\) from [#720](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/720), and average its squared downward displacement over the independent root:

$$
 \overline V=\mathbb E_{P,x}\Big[\mathbf1_{\{\Theta_x\in S\}}
              (a_b^{\rm fl}(\Theta_x)-a_b)_+^2\Big].
$$

Every actual failure \(a_b\le1/248\) on the arc costs at least \(248^{-2}\), including accidental and exact kernels. Therefore the **unshifted physical** terminal response obeys

$$
 P\{a_b>1/248\}\ge\tfrac13-e_b(\text{whole space})-61504\,\overline V. \tag{3}
$$

For all sufficiently large cutoffs \(e_b(\text{whole space})\le1/12\), so a uniform bound \(61504\,\overline V\le1/8\) would give the fixed gap probability \(1/8\). In original vacuum units write \(Y=\mathcal Z(t_b)/Q(t_b)\) as in [#749](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/749). The contact identity of that proof gives \(Y P\{a_b>1/248\}\le248^{2M}\) at \(M\) fixed quartet slots. In particular

$$
 Y\le4[248^{2M}+61504\,Y\overline V]
 $$

eventually. A finite uniform original-vacuum displacement budget suffices. The positive probability itself also follows by applying the contact identity in the reverse direction once \(Y\) is bounded.

One power of the physical density is used in \(\overline V\). On the augmented law use the conditional variances from [#722](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/722), beginning with the information \((x,\Theta_x)\): the exact squared prediction budget consists of the finer conditional variance, the variance of discarded means and the remaining conditional bias. It bounds \(\overline V\). Multiplying every term by \(Y\) gives its original-vacuum version. A source-preserving two-loop remainder controlled there by \(C\beta^{-3/50}\) would close the remaining estimate. A contribution persisting after that factor requires at least \(\beta^{3/50}\) growth in the corresponding amplitude before the gain. No spectral prediction estimate follows from the extensive pressure bound alone.

For the reverse stress test put \(E=\{a_b\le1/248\}\). When its probability satisfies the premise of (1), equations (1)–(2) give \(61504\,\overline V\ge(1/3-e_b(E))P(E)\). This includes fields with kernel saturation. Thus a winding selected this way cannot make a persistent low quartet disappear under an arc restriction. The proof establishes the physical holonomy supplier for translated readings, leaving the localized spectral error, complete source hierarchy and coupled trajectory open.

Replay from repository root:

    python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_top_winding_safe_arc_dec23.py
