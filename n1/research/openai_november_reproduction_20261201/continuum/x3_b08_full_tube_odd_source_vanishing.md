# X3: odd separated sources above a strict negative subpole threshold

This extends the certified strict-subpole zero limit across the
nonnegative mass cap, with explicit period scope. The [original
B08.3.5 witness cap, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_current_defect_20261201/mass/complete_heavy_mass_polynomial_margin.md)
is \([-1/2592,+1/2592]\), and its separate [determinant supplier
contract](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/62730ff0206b84aa915a358827b7b88c0dc86755/n1/milestones/B08_refinement_1_5.md)
requires every 3-divisible \(N\ge36\). Neither is replaced by a
screened interval. For each fixed \(0<b<b_{\rm pole}\), on the
fixed-physical-period cubic scaling \(a={\cal L}/N\),
\(\beta=4\log(N)/K\) with fixed \(K>0\), our theorem concerns
\[
       -b/\beta\le m_N\le \frac1{2592}.
\]
In particular it covers the narrower exploratory search interval
\([-1/(12N^4),+1/2592]\) eventually, not the whole negative cap.
Use the original temporal AP and admissible real spatial seam,
Wilson action, and full one-Majorana sources. Every compactly supported
smeared separated word with a local odd slot, fixed finite degree and
fixed bounded support in fine units at each insertion, and at most
polynomial normalization in \(a^{-1}\) and \(\beta\), tends to zero
faster than any fixed power of \(a\) along the compatible cubic tilings
below. These are the same physical source units and exact undivided
contact prescription as x3_subpole_odd_source_cauchy.md. This includes
the full electric plus magnetic odd source with both orientations.
No claim is made for literal fixed-plane or collision distributions,
macroscopically nonlocal dressings, or a propagation-critical
mass trajectory outside this tube.

## A. Positive masses separated from zero by \(b/\beta\): all periods

Choose a fixed \(0<b<b_{\rm pole}\). For \(m\ge b/\beta\), on **every**
gauge field \(\operatorname{Re}D_{m,s}=W_s+mI\succeq mI\), with the exact
seam signs in the original hopping stencil. Thus its inverse norm is
at most \(1/m\), and the fixed-orientation original Majorana Pfaffian
is positive: deform \(D\) to positive scalar identity within the
accretive Majorana-compatible matrices. The exponentially tilted
finite-range inversion with tilt proportional to \(m\) gives
\[
 \|\mathbf1_{S'}D_{m,s}^{-1}\mathbf1_S\|
 \le C m^{-1}e^{-c m d(S',S)}
 \le C_b\beta e^{-c_b d(S',S)/\beta}.
\]
The hopping coefficients are uniformly bounded over the stated cap.
In the full physical normalized Pfaffian expectation, no exceptional
mass is needed. An odd local slot forces at least one crossed Wick
edge; other pairs cost \(C_b\beta\). The full regulated source
estimate follows on any cubic period, and the same argument allows
rectangular periods for which the physical separations in lattice
units grow faster than the logarithmic screening length times
\(\log(a^{-1})\).

## B. Small positive and signed masses: re-run the #53 comparison

Use exactly #53's [signed chessboard proof at e06f7e5f](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md).
Tile the cubic \(N^4\) torus by \(L^4\) cubes with
\(\sqrt\beta\le L\le2\sqrt\beta\) and \(N/L\) even. These assumptions
hold cofinally on \(N=3\cdot2^j\), taking the smallest power of two
at least \(\sqrt\beta\). The new extension is
\[
                       -b/\beta\le m\le +b/\beta .
\]

1. Fix the same \(\lambda,b_1,c_1\) with strict \(b<b_1\) and
   \(c_1/4>b_1\). The mark threshold \(b_1/\beta\) involves
   \(W_s+\lambda D_{0,s}^\dagger D_{0,s}\) on each open cube,
   retaining the original interior rows. It has **no mass
   dependence** and is invariant under moving/removing a local
   seam by the same open-cube spin frame. Put \(P\) on all
   marked sites, \(A=c_1P/\beta\), \(R=I+\lambda D_{m,s}\).
2. The original accretive contact inequality continues on the
   whole symmetric interval. In fact
\[
\begin{split}
 R^\dagger\operatorname{Re}(D_{m,s}R^{-1}+A/2)R
 &\succeq W_s +mI+
  (\lambda-c_1\lambda^2/(2\beta))D_{m,s}^\dagger D_{m,s}
  + \tfrac{c_1}{4\beta}P,\\
 D_{m,s}^\dagger D_{m,s}
 &=D_{0,s}^\dagger D_{0,s}+2mW_s+m^2I .
\end{split}
\]
   Bound the coefficient of W and the coefficient of
   \(D_{0,s}^\dagger D_{0,s}\) from below by \(1-O(\beta^{-1})\)
   times their original coefficients, using \(|m|\le b/\beta\);
   \(m^2\) contributes nonnegatively. Drop cube cross terms
   exactly as in the donor proof. The resulting form dominates
   \((1-O(\beta^{-1}))(b_1/\beta)(I-P)+(c_1/4\beta)P-bI/\beta\),
   with strictly positive margin. \(R\) and \(R^{-1}\) remain
   uniformly bounded. The same argument works for every unitary
   probe spin seam. Thus the original field inverse has the
   \(C\beta\) bound outside marks where \(A=0\), and \(D_m+H\),
   \(H=(I+\lambda A)^{-1}A\), is uniformly gapped globally at
   scale \(1/\beta\).
3. With this extended inequality, the [same degree-wise source
   cofactor contraction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_contact_accretivity.md)
   and the original Pfaffian factorization give
   \(\max_k(c/\beta)^kF_k(m,s)\) bounded by the same lifted
   weight \(\det(I+\lambda A)^{1/2}\operatorname{Pf}(C(D_{m,s}+H))\)
   in the donor normalization. Positive orientation follows
   from the connected mass interval and accretivity on its
   positive part, keeping A fixed as the mass varies. The
   lift agrees exactly with the actual original positive
   weight on the no-mark event. Continuity provides defective
   kernel coefficients without division by a vanishing vacuum.
4. The signed original **same-mass** all-AP denominator is the
   one in the [extensive disseminated bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_disseminated_lift_cost.md).
   Its hypothesis is every real \(m_N\to0\), not one-sided
   convergence, and includes insertion of real \(O(1/\beta)\)
   disjoint scalar shifts with prefactors \(e^{O(N^4/\beta)}\).
   The fully disseminated bad-box pure probability depends
   only on the identical massless mark, so the extensive
   negative rate is unchanged. Uniformity on \(|m|\le b/\beta\)
   follows by applying the sequence statement to any sequence
   that would violate a fixed smaller negative rate. The
   [all-AP four-axis reflection](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_all_ap_reflection.md)
   is for \(m>-1\). Apply it to the same two even native box
   insertions \(Y_0,Y_1\) and expand the same product
   \(\prod(1+Y_1-Y_0)\). The factor \(\exp[-c L^4]\) per
   disseminated mark and \(L^4\ge\beta^2\) beat the
   \(N^4\) number of boxes, with precisely the (4)–(5)
   calculation of the donor.
5. Restore the actual physical seam using the same lifted
   gap for every unitary probe phase. The gauge-dependent
   \(H\) is identical for all such phases. Degree \(<N/2\)
   traces of \((D+H)^\dagger(D+H)\) consist of nonwinding
   words, so the [original Chebyshev comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_gapped_comparison_seams.md)
   gives the same \(C N^3\beta e^{-cN/\beta}\) log ratio.
   This is negligible compared to \(e^{-c'\beta^2}\) along
   the stated logarithmic family. Compare actual oriented
   partitions through the common good-event equality and bound
   exceptional undivided coefficients by the lifted weight.
   The result is exactly the donor's bound
   \[
   \frac{\int_{\rm any\ mark} e^{-\beta E}
                \max_k(c/\beta)^kF_k(m,s)}{Z_{m,s}}
       \le C e^{-c'\beta^2},
   \]
   uniformly on the extended interval and all sixteen
   real seams. No presumed monotonicity of a **normalized**
   marked probability or its partition was used.

The flat AP \(m=0\) field is still marked: an internal open cube,
after removing scalar seam factors, has a constant color/spin mode
of zero local massless form. Thus a pointwise free singular scale
\(\pi/N\) does not contradict this good-event claim. One uses an
inverse only on the good event; on bad fields use the displayed
undivided source bound.

## C. Consequence and precise cutoff gap

For \(|m|\le b/\beta\) on these tilings, apply the finite-range
inverse tilt on the common good event and pay \(C(\beta/c)^r
e^{-c'\beta^2}\) for each raw degree-\(2r\) component on the
complement. Each compact separated odd-slot word obeys
\[
  |\omega_N({\cal W})|
     \le C a^{-p}\beta^p
         \left(e^{-c\,d_{\min}/\beta}+e^{-c'\beta^2}\right),
  \qquad d_{\min}\ge\delta/a-O(1).
\]
Both terms beat all powers of a. A fixed-volume physical smearing
\(a^{4k}\sum\) costs a bounded compact cell volume; retaining
all electric orientations changes only the finite coefficient
bound. Odd overall parity is identically zero; an odd local slot
in an even total word gives the crossed contraction. Eventual
\(-1/(12N^4)\ge-b/\beta\), together with A, covers the entire monitored narrow
B08 tube on the compatible cofinal family, for **any choice** of
admitted \(m_N\) there, including a finite Ward-tuned one if found.

This rules out a nonzero separated polynomially renormalized
native gluino sector on that cofinal family; it also rules it out
for a purported all-cutoff limit that must agree along this family.
It does not exclude a separately prescribed incompatible sequence
unless a corresponding marked-block estimate is proved there.
Near-zero masses on incompatible periods, actual massless tuning
near the one-loop boundary outside this tube, and nonzero
renormalized contact distributions remain open. Capacity to solve
a fitted Ward mass in the tube is therefore logically different
from the capacity to obtain the target interacting SUSY continuum.
No score credit is asserted.

For a nonzero separated odd-source limit **along the compatible family**
within the broader cap, the combined theorem for each fixed
\(b<b_{\rm pole}\) also gives a necessary one-sided mass-location test:
\[
       \liminf_{N\to\infty}(-\beta m_N)\ge b_{\rm pole}.
\]
Otherwise some fixed \(b<b_{\rm pole}\) has infinitely many
\(m_N\ge-b/\beta\), and the same purported nonzero limit would have a
zero sublimit there. This neither proves that the boundary supports
propagation nor supplies a matching upper bound on \(-\beta m_N\).

Exact coefficient fixture: verify_b08_full_tube_contact_form.py replays
3860 rational sign/margin relations uniformly across both sides of zero.
The analytic lift and #53 comparisons, not these fixtures, yield the
physical limit statement.
