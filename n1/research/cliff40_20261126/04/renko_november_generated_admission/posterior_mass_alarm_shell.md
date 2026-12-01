# Joint local gauge alarms under the original pinned Wilson–Majorana posterior

Issue #138, cliff40-04, Wilson–Majorana C15, PR #274 at **c314346715d8feaee109cced66676fe5bbecacf8**. Issue owner Renko6626. Written calculation by OpenAI Codex, including the parent research agent’s Gaussian cancellation in (4)–(5). This result is for the first elementary bare \(L=3\) block, \(W=0\), \(V=I\), the original site and bond tags, AP spin seam, and every same signed mass \(|m|\le\gamma=1/108\). Fix the source geometry \(J,L',p>0\), the actual branch receipt, and the cell forest of the first-step comparison. Impose the source's paired, nonwrapping local collars and temporal arithmetic. All estimates below are uniform in the eligible torus. Test boxes in this proof may wrap.

For each cell \(x\), let \(X_x\) be the sum of squared **fundamental** chords from identity of all positive forest-sliced links with tail in \(x\), with identity on trunks. Explicit fixed-stage constants \(K_0,K_1>0\) below give, for every finite set \(D\) of distinct cells, \(\beta\ge1\) and \(u\ge0\),
\[
 \nu_I\{X_x\ge (K_0+K_1u)/\beta\text{ for every }x\in D\}
 \le e^{-u|D|}.                                                       \tag{1}
\]
The set \(D\) need not be separated. This estimate bounds the joint probability of actual alarms before any restriction to a good chart. It also yields every fixed local chord moment at its Gaussian scale, the original mass variance \(O(\beta^{-2})\), and an all-period rooted mass covariance bound \(O(\beta^{-1})\) at separations up to \(c\log\beta\) under the price condition below. A covariance between arbitrarily distant points on the good part of the law still needs a separate estimate.

## Sources and same-law representation

The first-step posterior, fermion matrix, orientation and mass source are [centered_physical_source_reference.md, lines 13–37 and 47–62](centered_physical_source_reference.md) and [weighted_root_hull_note.md, lines 145–179](weighted_root_hull_note.md), at the input head. In the physical orientation \(f=L^{-6N_c}\operatorname{Pf}(C_f M_f)/\operatorname{Pf}(C_f)>0\), where \(M_f=D_W(m)+Q^TQ\). We use \(M_f\) for the matrix to distinguish it from the exponent \(M\) in (1). On every real compact field \(\|M_f\|\le10,\ \|M_f^{-1}\|\le1/\gamma\). The all-compact gap and the Haar-ball and same-law scalar bounds are recorded in [actual_curved_periodic_entropy.md, lines 8–12 and 17–61](actual_curved_periodic_entropy.md). The pinned first-step scalar is the one at zero sources. The mass insertions below keep its original zero-shift denominator.

On the sliced coordinates generate the finite site tags using their true site probabilities and one uniform variable \(u_x\in[0,1]\) per site. Given these tags, generate each bond tag from its true connector-dependent probabilities with \(u_b\). Use any fixed ordering of each finite alphabet and inverse cumulative sampling, assigning endpoints on null intervals arbitrarily by a local rule. Zero weights receive no positive-measure interval. The products in the archive's definition of likelihood are precisely the conditional probabilities used in this construction. Each frame calculation, local mass and predicted bond only uses its designated rectangle(s), fine links, and the indicated site or bond uniforms. The root-fixed forest slice applies to each original tag. [Original kernel and tag probabilities, Block.lean lines 33–72](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L33-L72) · [Patch.lean lines 99–184](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L99-L184) · [root-fixed slice, sections 1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3cae3ae77c5606b1be91e309bfd443b83778d612/n1/research/cliff40_20261126/09/root_fixed_source_slice.md)

Consequently integration against the complete posterior can be performed on the product of the free-link Haar and uniform *base* measures with density proportional to
\[
 f(U)\exp[-\beta\textstyle\sum_x S_x(U,u)].
\]
Here \(S_x\) sums Wilson prices for the six positively oriented fine plaquettes per fine site with tail in \(x\) and the four outgoing coarse pin prices \(p\,d(P_b,I)^2/2\). Here \(d\) denotes the fundamental chord and \(P_b\) is the actual predictor at the sampled tags. The product of the noise normalizers is constant and cancels against the same physical integral. Multiplying it back recovers the original scalar denominator. At fixed uniforms a resampled field uses **its own** site/bond probabilities to recompute all affected tags. Conditional on the uniforms the free links remain weighted by the full action and Pfaffian. No independent distribution for the posterior fields or the physical tags is used.

## Two real local energy inequalities

Use the periodic max metric on cells for \(Q_j(x)\), the ball of integer radius \(j\). Set \(s=2(J+10)L+10\), a conservative integer radius in *cells*. The basic fine patch has radius \((J+3)L\), its shifted endpoint lies \(L\) fine steps away, and the paired plaquette collar for a cell has fine radius \((J+6)L+2\). The cell containing a fine tail and the incident crossing add at most one cell each. Thus \(S_x\), including the inverse sampling of the two endpoint tags and the complete guards, only reads links in \(Q_s(x)\) at fixed uniforms. Actual frame selection on a minimizing branch is the unique minimizer of a cost on that finite patch. On fallback branches the finite choices and weights also only use the indicated patch.

Use the constants of the pinned energy estimate, \(R=(J+4)L,\ d_0=(8R+1)^2,\ D_P=32R\,d_0(C_F+1),\ A=(2L^4-1+L)d_0+D_P\), \(C_F=\max(2,\mathrm{alignCost}(P))\). The fixed-geometry all-tag comparison gives \(d(P_b,W_b)\le D_P\max_f d(U_f,I)\) for the straight fine transport \(W_b\) and rectangle faces \(f\). The internal forest lasso or crossing lasso then gives \(d(U_e^F,I)\le A\max_f d(U_f,I)+\max_b d(P_b,I)\) for every link in the cell, including the coarse pin for a crossing. The all-tag proof only uses local face chords and true connector/predictor comparisons and is valid even when its right side exceeds two. [Fundamental-chord path bounds, equations (1)–(3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3cae3ae77c5606b1be91e309bfd443b83778d612/n1/research/cliff40_20261126/09/coarse_lift_reference.md) · [All-tag unrestricted comparison, lines 19–28 and 60–65](actual_curved_periodic_entropy.md)

Write \(X(E)=\sum_{x\in E}X_x,\ S(E)=\sum_{x\in E}S_x\) and \(H=16L^4\). Uniformly for every augmented configuration,
\[
 0\le X_x\le H,\qquad X_x\le a S(Q_s(x)),\qquad S_x\le b X(Q_s(x)),
 \quad
 a=16L^4(A^2+1/p),\quad b=48L^4+2p(L+4D_P)^2.                    \tag{2}
\]
Indeed the previous fundamental lasso bound, \((a_1+a_2)^2\le2(a_1^2+a_2^2)\), and the face and pin prices give the middle inequality after counting at most \(4L^4\) links. Conversely each face chord is at most four times the largest link chord in this collar and each straight transport chord is at most \(L\) times that maximum. The comparison for \(P_b\) then gives its chord at most \(L+4D_P\) times the maximum. Squaring, multiplying by the relevant prices and summing proves the last inequality.

Set \(v=(2s+1)^4,\ A_0=av,\ B_0=bv,\ \theta=(2A_0B_0)^{-1}>0\). Each cell occurs at most \(v\) times under a radius-\(s\) count, also across periodic seams. Hence for every center and \(j\ge0\),
\[
 X(Q_j)\le A_0 S(Q_{j+s}),\qquad S(Q_{j+s})\le B_0 X(Q_{j+2s}).    \tag{3}
\]

## Simultaneous replacement and its exact normalized probability

For a marked cell \(x\) with \(X_x\ge t>0\), use the **first** \(i\ge0\) for which with \(j=2si\),
\[
 X(Q_{j+2s}(x)\setminus Q_j(x))\le\theta X(Q_j(x)).
\]
Such \(i\) exists because the torus is finite and a full-torus box has an empty shell. Every failed smaller shell multiplies its preceding mass by a factor larger than \(1+\theta\), so \(X(Q_j(x))\ge t(1+\theta)^i\). This factor pays for the entropy of replacing larger boxes.

Fix in advance finitely many distinct owners \(x\) and indices \(i_x\) whose expanded balls \(Q_{j_x+2s}(x)\) are disjoint. At fixed uniforms and exterior free links, let \(\mathcal A\) be the event that each prescribed index is the first good index for its indicated alarm. Reset all free links in the selected inner balls \(Q_{j_x}(x)\) to arbitrary values with angle at most \(\beta^{-1/2}\) from identity. The actions centered outside \(\bigcup_x Q_{j_x+s}(x)\) agree exactly for the two fields. The shells in (3) stay fixed. In the new field the inner mass of each box is at most \(4L^4|Q_{j_x}|\beta^{-1}\). Applying (3) to the old and new fields gives, for every old field in \(\mathcal A\) and every reset field,
\[
 S_{\rm old}-S_{\rm reset}\ \ge\
 \sum_x\left[\frac{X_{\rm old}(Q_{j_x})}{4A_0}
       +\frac{t(1+\theta)^{i_x}}{4A_0}
       -\frac{4 B_0 L^4}{\beta}|Q_{j_x}|\right].                    \tag{4}
\]
Indeed (3) and the selected shell bound first give \(X_{\rm old}(Q_{j_x})/(2A_0)\) in place of the first two terms. Keep half of this price for the old-field integration. In particular boundary Wilson plaquettes that straddle a reset box and the exterior are charged in \(S(Q_{j+s})\).

The Pfaffian ratio costs only the changed volume. If links with tails in the union \(E\) of reset cells are changed, rows of \(M_{f,\rm old}-M_{f,\rm reset}\) lie in \(Q_1(E)\). Wilson hops have endpoint cells at distance at most one; all paths of \(Q\) and its within-cell Gram stay in their original cell. Thus the rank is at most \(12L^4\,3^4|E|\). At least the complementary dimension of eigenvalues of \(M_{f,\rm old}M_{f,\rm reset}^{-1}\), counted with algebraic multiplicity, equals one since its difference from identity has this rank bound. Every eigenvalue has modulus at most \(10/\gamma\) by the two compact operator norms. Taking the positive square root of the determinant quotient and using the original real orientation yields
\[
 f_{\rm old}/f_{\rm reset}\le (10/\gamma)^{486 L^4|E|}.
\]
This applies to singular unpinned fine Wilson matrices because only \(M_f\) is inverted.

The old-field Gaussian integral and the reset-ball measure involve the **same number** \(k\le 4L^4|E|\) of free links. For one SU(2) link of angle \(\phi\in[0,\pi]\), \(d(U,I)=2\sin(\phi/2)\ge2\phi/\pi\) and normalized Haar has density \(2\sin^2\phi/\pi\). Consequently
\[
 \int e^{-\beta d(U,I)^2/(4A_0)}\,dU
 \le \frac2\pi\int_0^\infty \phi^2 e^{-\beta\phi^2/(\pi^2 A_0)}\,d\phi
 = G\beta^{-3/2},\qquad G=\tfrac12\pi^{5/2}A_0^{3/2}.
\]
The Haar probability of a reset ball of angle at most \(\beta^{-1/2}\) is at least \(\beta^{-3/2}/24\) for \(\beta\ge1\), using \(\sin\phi\ge\phi/2\) there. At fixed exterior and all uniforms, integrate the old/new pointwise weight comparison over \(\mathcal A\) and the reset ball. Enlarge the old-field Gaussian integral from \(\mathcal A\) to the product Haar on the \(k\) links, yielding \((G\beta^{-3/2})^k\). The reset-weight integral is at most the full conditional denominator, which is positive. Dividing by the measure of the reset ball cancels \(\beta^{-3k/2}\) exactly from the upper bound. The bound is
\[
 \Pr(\mathcal A\mid {\rm exterior},\text{all uniforms})
 \le\prod_x \exp\left[C_*(4si_x+1)^4-
            \frac{\beta t(1+\theta)^{i_x}}{4A_0}\right],
\quad
 C_*=L^4[4B_0+486\log(10/\gamma)+4\log\max(1,24G)].                \tag{5}
\]
The estimate survives integration against the actual outer marginal. Treating the old-field integration region only by its volume would lose a factor \(\log\beta\) in the local energy scale.

## Joint alarm estimate

In a configuration with all alarms in \(D\), assign the first good index to each mark. Select owners greedily in decreasing order of that index, using a fixed tie order, and keep a ball when its expanded radius-\(2s(i+1)\) region is disjoint from all balls already kept. Every skipped center lies within distance \(4s(i+1)\) of a retained owner of index \(i\), by the intersection and larger radius of the retained region. Therefore
\[
 |D|\le\sum_{\rm owners} h_i,\qquad h_i=(8s(i+1)+1)^4.              \tag{6}
\]
The metric triangle inequality and torus ball size upper bounds hold for wrapping and saturated balls.

Write \(q=1+\theta\) and set
\[
 K_0=4A_0\sup_{i\ge0}q^{-i}[C_*(4si+1)^4+h_i+i+1],\qquad
 K_1=4A_0\sup_{i\ge0}q^{-i}h_i.                                     \tag{7}
\]
These constants are explicit: one may replace each polynomial by its coefficient sum times \((i+1)^4\), then use \(\sup_i (i+1)^4/q^i\le 24(1-1/q)^{-5}\) from \((i+1)^4\le24 {i+4\choose4}\). For \(t=(K_0+K_1u)/\beta\), (5) pays \((u+1)h_i+(i+1)\) per owner. For each fixed set of owners and indices retained by the algorithm, apply (5) to the larger fixed-box event, dropping the skipped centers' constraints. Only tuples satisfying the deterministic coverage (6) occur. Charge \((u+1)|D|\) first. The remaining sum can be enlarged to all owner subsets and all nonnegative index tuples. Its bound is
\[
 \sum_{D'\subset D}\prod_{x\in D'}\sum_{i\ge0}e^{-(i+1)}
   =[1+1/(e-1)]^{|D|}\le e^{|D|}.
\]
This proves (1) and includes the empty mark set. The construction never removes any original tag sector or conditions on an independent gauge mode.

For \(\beta t\ge 2K_0\), choose \(u=\beta t/(2K_1)\). Then \((K_0+K_1u)/\beta\le t\), hence
\[
 \nu_I\{X_x\ge t\ \forall x\in D\}
 \le \exp[-\beta t |D|/(2K_1)].                                     \tag{9}
\]
In particular the complement of a fixed all-small chart \(X_x<t\) for all cells has probability at most \(N_c\exp[-\beta t/(2K_1)]\). For a chart specified through every free fundamental link angle \(<r\le\pi\), one may use the sufficient condition \(X_x<4\sin^2(r/2)\) for every cell. A union bound gives the stated complement price also for that angle chart. For a single cell and \(k\ge1\), layer-cake integration of the unit exponential tail in (1) and Minkowski give
\[
 \|X_x\|_{L^k}\le [K_0+K_1\Gamma(k+1)^{1/k}]/\beta .
\]
Indeed \(\Pr((\beta X_x-K_0)_+>K_1 v)\le e^{-v}\) for all \(v\ge0\). These bounds include adjacent multi-cell alarms and allow any selected finite moment order.

## Consequence for the original commuting mass

For \(\epsilon_x\) the maximal adjoint error on links incident to the cell, \(\|\mathrm{Ad}(U)-I\|\le2d(U,I)\). Thus \(\epsilon_x^2\le4X(Q_1(x))\), and the original RMS parameter satisfies \(\sigma^2=\sup_x E\epsilon_x^2\le4\cdot3^4(K_0+K_1)/\beta\). The fourth moment satisfies \(t_2:=\sup_x\|\epsilon_x^2\|_2\le4\cdot3^4(K_0+\sqrt2 K_1)/\beta\).

For completeness, the transfer uses only the existing single-kernel estimates, with a scalar multiplier. Put \(R=M_f^{-1}, R_0=M_{f,0}^{-1}, \Delta=M_f-M_{f,0}\), \(u_0=\gamma^{-1}, \ell=2(L-1)\), \(d_*=8+2\ell,\ a_*=8/3+5\ell^2/3\). For any bounded, constant-colour-conjugation-invariant complex scalar \(w\), let \(t_w=\sup_x E_{\nu_I}(|w|\epsilon_x^2)\). Equations (4)–(6) of [centered_physical_source_reference.md](centered_physical_source_reference.md) give, with their finite-measure proof,
\[
 \|E[w\Delta]\|\le a_*t_w,\qquad
 E[|w|\|\Delta v\|^2],\ E[|w|\|\Delta^*v\|^2]\le d_*^2t_w\|v\|^2 .
\]
For the first estimate, twirl each single adjoint link/path \(O\) with the **same scalar** \(w\): \(E[w(O-I)]=I\,E[w(\operatorname{tr}O-3)]/3\). The absolute trace difference is \(\|O-I\|^2\), bounded by the squared path length times the incident defect. Expand the within-cell \(Q^TQ\) into its two linear and one quadratic differences; the quadratic pairing uses Cauchy–Schwarz with the positive weight \(|w|\). For the second estimates apply the original deterministic-vector path and hopping bounds under \(|w|d\nu_I\); each path length is at most \(\ell\), and \(\|Q\|\le1\). Writing \(J=Q-Q_0\), the Gram difference is the self-adjoint matrix \(Q^TJ+J^TQ_0\).

Applying these estimates to \(R-R_0=-R_0\Delta R_0+R_0\Delta R\Delta R_0\), using the two deterministic vector bounds on the outside of the random \(R\), gives \(\|E[w(R-R_0)]\|\le (u_0^2a_*+u_0^3d_*^2)t_w\). Let \(q_y=\tfrac12\operatorname{Tr}(P_yR)\), \(q_y^0=\tfrac12\operatorname{Tr}(P_yR_0)\), and take \(w=\overline{q_y-q_y^0}\), bounded and invariant at \(V=I\). Since \(P_y\) has rank 12 and \(t_w\le\|q_y-q_y^0\|_2 t_2\), one obtains
\[
 \sup_y\|q_y-q_y^0\|_2\le6(u_0^2a_*+u_0^3 d_*^2)t_2,\qquad
 \sup_{y,z}|\operatorname{Cov}_{\nu_I}(q_y,q_z)|=O(\beta^{-2}).       \tag{8}
\]
The complex conjugate is used only to test the absolute second moment; the physical covariance in (8) is bilinear. This is a bound on the **actual posterior fluctuation** of the invariant, unsmeared mass source.

For the rooted hull seminorm restricted to pairs at cell \(d_1\)-distance \(\le T\), each endpoint of a shortest hull meeting the anchor lies within \(T\) of it. Thus there are at most \(L^8(2T+1)^8\) ordered fine pairs at that anchor, and each weight is at most \(\tau_*^2 e^{2\kappa}e^{(\kappa/B+\mu)T}\) by the original cover definition. Combining with (8) proves \(O(\beta^{-1})\) on **all eligible volumes** for \(T\le c\log\beta\) and \(c(\kappa/B+\mu)\le1-\delta\) with fixed \(\delta>0\), all radii unchanged. This includes the full extent on admissible tori with diameter in that range. With growing \(B\) and required larger collars, this statement can still be applied as a restriction on *tested separations* with the entire true posterior retained. Beyond \(T\), (1) controls joint exceptional local marks but supplies no decay for the connected mass response on their complement.

## Exact finite controls

The executable block below exhausts three-valued one-dimensional periodic energy fixtures. Exact integer arithmetic checks first-shell growth, disjoint enlarged selection, coverage of every marked point, and the simultaneous action inequality in a local positive comparison where \(X=S\). The last integer checks certify the polynomial price used in (7). These fixtures test the combinatorics and the signs of (4); the original four-dimensional gauge probability is proved in the argument above.

~~~python
from fractions import Fraction
from itertools import product
from math import comb

fixtures = owners = multi = polynomial = 0
for side in [*range(3, 10), 32, 48]:
    def ball(center, radius):
        return {(center + j) % side for j in range(-radius, radius + 1)}
    if side < 10:
        configs = product(range(3), repeat=side)
    else:
        configs = (tuple(v if x in points else 0 for x in range(side))
                   for shift in range(side) for width in (0, 1, 2) for v in (1, 2)
                   for points in [{(base+d+shift) % side
                                   for base in (0, side//2)
                                   for d in range(-width, width+1)}])
    for energy in configs:
        marks = [x for x in range(side) if energy[x] >= 1]
        if not marks:
            continue
        def mass(cells):
            return sum(energy[x] for x in cells)
        candidates = []
        for x in marks:
            i = 0
            while True:
                inner = ball(x, 2*i)
                expanded = ball(x, 2*i+2)
                if 2*mass(expanded-inner) <= mass(inner):
                    assert 2**i*mass(inner) >= 3**i
                    candidates.append((i, x, inner, expanded))
                    break
                i += 1
        selected, used, covered = [], set(), set()
        for item in sorted(candidates, reverse=True, key=lambda z:(z[0],z[1])):
            i, x, inner, expanded = item
            if not (expanded & used):
                selected.append(item)
                used.update(expanded)
                covered.update(ball(x, 4*(i+1)))
        assert set(marks) <= covered
        assert sum(len(z[3]) for z in selected) == len(used)
        assert sum((8*(z[0]+1)+1) for z in selected) >= len(marks)
        changed = set.union(*(z[2] for z in selected))
        old_local = sum(mass(ball(x, 2*i+1)) for i,x,_,_ in selected)
        new_local = sum(mass(ball(x, 2*i+1)-changed) for i,x,_,_ in selected)
        assert 2*(old_local-new_local) >= sum(mass(z[2]) for z in selected)
        assert 4*(old_local-new_local) >= sum(mass(z[2]) + Fraction(3, 2)**z[0]
                                              for z in selected)
        fixtures += 1
        owners += len(selected)
        multi += len(selected) > 1
assert multi > 0
for i in range(1000):
    assert (i+1)**4 <= 24*comb(i+4, 4)
    polynomial += 1
threshold_checks = gaussian_cancellations = 0
for k0, k1, temp, extra in product(range(1, 8), range(1, 5), (1, 3, 7, 13), (0, 1, 5)):
    threshold = Fraction(2*k0, temp) + Fraction(extra, 7)
    power = temp*threshold/(2*k1)
    assert (k0+k1*power)/temp <= threshold
    assert -power == -temp*threshold/(2*k1)
    threshold_checks += 1
for sqrt_beta, free_count, haar_const in product(range(1, 9), range(21), (1, 3, 8)):
    numerator = Fraction(haar_const, sqrt_beta**3)**free_count
    denominator = Fraction(1, 24*sqrt_beta**3)**free_count
    assert numerator/denominator == (24*haar_const)**free_count
    gaussian_cancellations += 1
print(fixtures, owners, multi, polynomial, threshold_checks, gaussian_cancellations)
~~~

Replay from this directory: `sed -n '/^~~~python$/,/^~~~$/{ /^~~~/d; p; }' posterior_mass_alarm_shell.md | python3 -I -B`. Exit 0. Output `29984 30464 480 1000 336 504` counts configurations, selected owners, configurations with multiple disjoint owners, polynomial inequalities, fixed-threshold substitutions in (9), and equal-count Haar-volume cancellations, respectively. The gauge comparison and integral estimates are the written proof.
