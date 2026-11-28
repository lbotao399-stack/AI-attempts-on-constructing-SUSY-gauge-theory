# C15 exact physical central quotient of the between-intercell scalar mean

Same full selected positive AP N6→2, m=−1/2592,b=1,βW=8, all original capped residual intra-cell/reduced root chart and all 1728 full intercell variables. Original October 3456e5e75cf8d4cd558955a5c7638fba2d68f464 Block b5b53828c5fb3fe94e1a69a4b0a24625371290ad, Patch 1ba0ee683120d9355e9501b8139a31e8b8b752b8, NOTE15 17afe8b9a789252b287ff4faab11af546ad16052/e1a695158d0d8dc34b9537e7fa439afc77c68f79. Let X be all 2176 original intra-cell residual variables, cap .003, and Y all original true intercell. T=tr B_empty is the actual gauge-invariant single-source scalar trace of full lifted S=I−Q L^-1 Q*, in literal original Clifford split. More generally any bounded root-invariant scalar F(X,Y) pointwise invariant under central changes to adjoint intercell links can replace T. Restrict neither X nor Y further.

## Exact 256 sign directions on real full support

In the original fine-to-coarse rooted gauge tree, 1280 tree links are fixed in the chart. Positive intercell link (x,a) has x_a=1 mod3. Each of the 7776 genuine Wilson faces has zero, two, or four intercell links. The exact enumerate from original 3^4 cells and fixed clear-first-nonzero signed offset tree gives:
  zero intercell and cap variables: 3456;
  two intercell, with cap variables: 2368;
  two intercell, without cap variables: 1088;
  four intercell, without cap variables: 864.
Multiplying any chosen original intercell links by independent central signs leaves adjoint D_W unchanged pointwise, leaves Q untouched (only within cells), and keeps positive oriented Pf and the same canonical Schur trace exactly at each (X,Y). Side action changes a fundamental plaquette only by the product of its intercell signs, not by complex conjugation. To preserve *all plaquettes involving some active cap X individually*, require each of the 2368 two-intercell cap faces' two signs equal. This is the full subgroup ruled by these equality constraints, not a claim about maximal possible invariance after integration. The graph on 1728 actual intercell links has 256 components, with component width/count {1:48,3:80,9:112,27:16}, from exact union-find. One independent sign per component. On the other 1952 physical faces, the switched Wilson ratio may be huge but depends on Y and fixed tree identities only, NEVER X. The full primitive plaquette incidence has GF(2) rank 237 on these 256 bits; the remaining flat kernel rank 19 consists of the 15 independent coarse root center gauge changes plus 4 global torus center twists. This follows also from the ordinary fine torus coboundary and four periods: since intra-cell link central signs vanish, exact site gauge representatives are constant on each original cell, and the four period representatives may choose true intercell seams instead of cap links. Thus 237 of the exact quotiented directions are Wilson physical flux changes, not merely gauge duplicates. No equidistribution of these sectors assumed.

If μ is original source-free positive W/Pf at z=0, normalized conditional μ(X|Y) is therefore **identical** for all Y in the same finite sign orbit \bar Y after its scalar Y-only Wilson factor cancels. No cap central or ambient root holonomy need be small. T itself is pointwise equal between them, so m0(Y)=E_μ[T|Y] is exactly measurable on \bar Y. In the physical law of total variance
  Var_0(T)=E_0 Var_0(T|Y)+Var_0(E_0[T|Y]),
the second summand has zero contribution from conditional variation among any of the 2^256 orientations in each discrete orbit. This proves an exact between-intercell collapse, not a change to the actual W distribution over orbits: Wilson multipliers must still determine their true weights in any quotient integral.

## Quantitative same-D bound after the true measured coarse output

For measured z=log2 marginal fine law ν with actual four T/I caps and 60 other Haar marginals, exact full original root- and tag-averaged Kbar(X,Y), with common global constants removed, lies in one uniform [l,u] with R=u/l<1.013. This is exactly the root-*invariant* fine scalar use of that bound; it is not a transfer statement for orientation-dependent source marks. Kbar can break the sign symmetry and reweight cap variables. Thus conditional ν(X|Y) on one real orbit member is μ_\barY tilted by its own w_Y(X)∈[l,u]. No independence from X or between sign members assumed. If v=E_μ w_Y then Var_μ w_Y ≤(u−v)(v−l) and Var(w_Y)/v²≤(u−l)²/(4ul), by maximizing over v in [l,u]. Consequently
  |m_z(Y)-m0(\bar Y)| ≤ sqrt(Var_(μ_\barY) T) * (R−1)/(2 sqrt R).
For any exact observed conditional distribution of sign orientations Y within \bar Y, variance ≤ quadratic mean of displacement from m0(\bar Y). Thus
  Var_ν(m_z(Y)|\bar Y) ≤ 4.171e−5 Var_(μ_\bar Y)(T).
Since dν(X|Y)/dμ_\barY≥1/R, comparison of variance via infimum over constants also yields
  E_ν Var_ν(m_z(Y)|\bar Y) ≤ ((R−1)²/4) E_ν Var_ν(T|Y) <4.2251e−5 E_ν Var_ν(T|Y).
Using the independently certified native cap conditional gap (ea8dace14e24d131748321ccdd69a1ce1daa6eb90a60325cfd591bcd8732078a) on the actual root-invariant measured marginal gives this between-sign contribution ≤5.844e−5 times the sum of genuine one-cap conditional variances. All likelihood ratios are formed on the same physical source-free denominator and never divide an absolute signed measure.

The still unpaid term is Var_ν(E_ν[m_z(Y)|\bar Y]), on the quotient intercell directions including all noncentral angles and remaining central flux directions; no smallness or final quartet sign asserted. The resolved term is exact/small in this one real block, not uniform conditional mean control across the whole intercell configuration space. Replay python3 -I -B -W error verify_intercell_center_orbits.py. No Git/GPU/sampling.

