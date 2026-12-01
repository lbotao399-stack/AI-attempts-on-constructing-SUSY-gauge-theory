# Actual bare conditional integration at small nonzero curvature

Issue #138 / C15, scope of PR #274, Wilson–Majorana. Input `0a5c1507914a5cb185e5987fb022e9cd8f1ad7be`. Issue assignee Renko6626. Derivation by OpenAI Codex as an internal AI research contributor. The output proved here is a real conditional integral estimate. It supplies a nonzero mixed canonical contact and a retained quadratic next-pin gap on bounded-period curved backgrounds, independently of the old E6 activity tickets.

## Physical inputs

* At `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`, `YM/RG/Block.lean` 36–79 and 123ff give the original tagged predictor, likelihood, normalized pin and summed kernel. `YM/Branch/Covariant.lean` 11–70 gives the translated tag bijection, channel and gauge covariance. `YM/Push/STATIONARY_UNIFORM/FrameMin.lean` 44–60 defines `ClosePaths` and proves `cluster_root`. `YM/RG/Masks.lean` 29–45 gives literal fundamental face flags.
* At repository `3cae3ae77c5606b1be91e309bfd443b83778d612`, `n1/research/cliff40_20261126/09/coarse_lift_reference.md` §§1–2,5 gives the cell lift, all-tag geometric comparison (1)–(3), and the all-compact reference gap (5)–(8). In the same directory `actual_local_rms_bridge.md` §§1–2,4,7 gives the bare oriented Pf bounds, same-mass entropy comparison, normalized physical Schur identity and deterministic-vector RMS bounds. Its §7 takes flat targets. The curvature error and subgroup counting below are additional steps. `root_fixed_source_slice.md` §§1–2 gives the one joint Haar projection.
* Physical W5 pin `a901387556ac578738baa8c5e0c5360bcc865656`, `n1/research/october_route_20261125/w5_soul_step/conditional_measure/{odd_ratio_and_complex_tube.md,operator/open_covariance_supplier.md}`, respectively (7), (11)–(14). For quaternionic reality and the ordered canonical sources see `72cd7b4a952082f23555239bfa7ea9eef3b4bca4`, `n1/research/october_route_20261125/w2_fermion_block/body_soul/reality_and_complete_sources.md` (1),(4),(17)–(20). At the PR input above use `actual_mixed_source_quartic_lower_20261201.md` §§1–2 and `actual_mixed_quartic_all_period.md` (A)–(F), §3, in this directory.

Take the first elementary bare ratio $L=3$, $W=0$, fixed actual patch order $J$, fixed positive pin penalty $p$, original Branches receipt, admitted signed mass $|m|\le\gamma=2/[L^3(L^2-1)]$. Impose the source's finite torus, thermal arithmetic, paired nonwrapping rectangular collars and proper geometry for the two distinct interior spatial hops. Use aligned antiperiodic spin seams, every spin/color, the actual all-shortest-path $Q$, and the original positive bare oriented Pf multiplier $f_m$. $N_c$ and $N_f=L^4N_c$ count coarse and fine sites. Positivity here is the proved property of this bare conditional scalar multiplier. The original exterior-source numerator and its signed normalization are retained.

Let $V$ be a real coarse configuration, and put $w=\max_p d(V_p,I)$ in the fundamental chord. Suppose translations in a subgroup $T$ of the coarse torus fix every oriented link of $V$, with index $h=N_c/|T|$. A gauge transform of such a $V$ is also allowed, by actual covariance. Claims uniform in the period hold for uniformly bounded $h$. All formulas below display the $h$ dependence. For a target which is a gauge transform, statements about signs or chosen color components use the corresponding gauge-frame interpretation specified below.

## 1. A curved lower bound on the actual partition integral

Let $U^\#(V)$ place identity on the internal cell links and the appropriate $V_b$ on each crossing. On any fine elementary face double crossings give precisely the coarse face, one crossing direction gives two cancelling copies of the same link, and zero crossings give the identity. This remains true through the periodic seam of the gauge bundle. Each straight root-to-root fine transport of length $L$ equals $V_b$.

Write $R=(J+4)L, d_0=(8R+1)^2, C_F=\max(2,\mathrm{alignCost}(P))$, and set

```
D = 32 R d_0 (C_F+1),       C_pin = L+4D,
K_pin = 48+2p C_pin²/L⁴,    K_c = 6+4p D²/L⁴.
```

In every declared rectangle whose face chords are bounded by $t$, the temporary coordinate tree in `coarse_lift_reference` §2 bounds the chord of each residual link by $d_0t$ and each relevant route by $8R d_0t$. In the minimizing branch `FrameMin.cluster_root` consumes only the minimizing property and this `ClosePaths` bound. The strict threshold in the different lemma `minimizing_used` is unnecessary because we also handle the actual axial fallback directly (two such path costs). Every connector then differs from the straight root transport $W_b$ by at most $2(C_F+1)8R d_0t$. A fallback prediction is one such connector. A minimizing prediction at distance greater than twice that radius from $W_b$ would have larger mean squared chord than the candidate $W_b$, with the actual nonnegative unit-sum tag weights. Hence $d(P_b,W_b)\le Dt$ on either branch. This argument applies for any $t\ge0$, even when the numerical bound exceeds the chord diameter. It requires all determining rectangles, and does not differentiate a minimizer.

For $\beta\ge1$ take $d=\beta^{-1/2}$. Consider the product Haar ball in which each positive fine link has angle at most $d$ around its respective reference link. It has probability at least $(d^3/24)^{4N_f}$: the single-link SU(2) radial density is $2\sin^2\theta/\pi$ and $\sin\theta\ge\theta/2$ for $0\le\theta\le1$. The angle bound implies chord at most $d$. On this ball unitary telescoping gives each fine face chord at most $w+4d$ and $d(W_b,V_b)\le Ld$; thus $d(P_b,V_b)\le C_{\rm pin}d+Dw$ for **every original tag**. For

```
S_V = S_W(U) + p ∑_b price(V_b P_b(U,k)⁻¹),
Z*(t) = ∫ ∑_k likelihood(U,k) exp(−t S_V) f_m(U) dHaar(U)
```

use $\mathrm{price}=d_{\rm chord}^2/2$, $6N_f$ fine faces and $4N_c$ coarse positive bonds. On the ball,

$$
S_V/N_f\le3(w+4d)^2+(2p/L^4)(C_{\rm pin}d+Dw)^2
        \le 2K_{\rm pin}d^2+K_cw^2.                                      \tag{1}
$$

The original noise normalizer is independent of $U,k,V$ and cancels from the normalized law at its chosen temperature. $Z^*(\beta/2)$ is an auxiliary integral at the **same** $m,f_m,p$, kernel choices and tag law. The literal tag likelihoods sum to one for every $U$ and $L^{-6N_c}\gamma^{6N_f}\le f_m(U)\le L^{-6N_c}10^{6N_f}$. Lower-bound $Z^*(\beta)$ on the entire Haar ball by its probability times the lower Pf bound and $\exp[-N_f(2K_{\rm pin}+\beta K_cw^2)]$. Upper-bound $Z^*(\beta/2)$ by the upper Pf bound. Jensen applied to the exact ratio $Z^*(\beta/2)/Z^*(\beta)=E_{\nu_V}\exp(\beta S_V/2)$ gives

$$
E_{\nu_V} S_V/N_f\le E_*=
 2K_c w^2+(2/\beta)[6\log(10/\gamma)+2K_{\rm pin}+4\log24+6\log\beta].
                                                                    \tag{2}
$$

No restriction on translation symmetry was used in (1)–(2). The integration law here is the normalized full tagged bare conditional at $V$, including all hard branches and rough fine configurations.

## 2. Restoring pointwise local moments by the price of the translation orbit

Coarse translations in $T$ permute the tag array and preserve $V$. The original channel identities, block-covariant Wilson operator and signed antiperiodic translation of fine/coarse fermion coordinates preserve the fixed-$V$ law. At each fine plaquette orbit of fixed cell offset and orientation, and each coarse positive pin orbit of fixed orientation, the action of $T$ is free. Each orbit has $N_c/h$ distinct terms. By their nonnegativity and their common mean, (2) gives at every face/bond

$$
 E_{\nu_V} d(U_f,I)^2\le 2hL^4 E_*,
 \qquad E_{\nu_V} d(V_b,P_b)^2\le 2hL^4 E_*/p.                     \tag{3}
$$

For roots $X$, retain the original complete collar of fine radius $R_{\rm loc}=(J+6)L+2$, $N_P=6(2R_{\rm loc}+3)^4$, all at most eight incident directed pins, and the actual cell forest, with no equivariance assumption on that forest. With $P_X,N_X$ the maximal face/pin chords there and $A=(2L^4-1+L)d_0+D$, the all-tag path argument bounds the actual sliced adjoint link defect by $\epsilon_X\le\min(2,2[A P_X+N_X])$. A gauge transform of $V$ can be transported by the gauge extended constantly on each fine cell; chords of the correspondingly conjugated local links, faces and pins are unchanged. Apply max-square bounded by sum of squares and Minkowski to get

$$
 \sup_X(E_{\nu_V}\epsilon_X^2)^{1/2}\le
 s_h:=\min\{2,2[A\sqrt{2N_PhL^4 E_*}+\sqrt{16hL^4 E_*/p}]\}.          \tag{4}
$$

The square root of the orbit index is essential to this inference from total energy. At fixed positive curvature the limit bound need not vanish. It can be made as small as any fixed positive stage threshold by first making $w>0$ small at bounded $h$, then taking $\beta$ large. All bounds hold for the indicated finite parameter values, including $w=w(\beta)$.

## 3. Two actual forward coefficients

Let $R_U=(D_W(m,U^F)+Q_U^TQ_U)^{-1}$, $D_U=L(I-Q_UR_UQ_U^T)$; superscript $\#$ denotes the corresponding deterministic lifted fine field at the identical mass. The coefficient $D_{\rm out}=E_{\nu_V}D_U$ is exact after physical degree-two extraction. Put $\ell=2(L-1), c_M=8+2\ell, c_T=c_M/\gamma^2, c_H=\sqrt L(\ell/\gamma+c_T), c_K=L(2\ell/\gamma+c_T), H_{\max}=\sqrt L/\gamma$. The deterministic-vector RMS proof in `actual_local_rms_bridge` §2 and `actual_mixed_quartic_all_period` (A)–(C) applies to (4) at this fixed $V$. Explicitly, $\Delta Q,\Delta Q^T,\Delta M$ acting on deterministic unit vectors have $L^2(\nu_V)$ norm at most $\ell s_h,\ell s_h,c_M s_h$. Using $A_U=R_U Q_U^T$, expand

$$
A_U-A_\#=R_U\Delta Q^T-R_U\Delta M A_\#,
\qquad Q_U A_U-Q_\#A_\#=Q_U(A_U-A_\#)+\Delta Q A_\# .
$$

The right-side arguments of the defect estimates are deterministic and the remaining random factors have their pointwise compact norm bounds. The analogous identity $R_U-R_\#=-R_U\Delta M R_\#$ gives the contact estimate. Hence for the actual kernels $H=\sqrt L A_U, K=-C_cD_U, T_f=-R_U C_f^{-1}$, each difference from its reference acting on a deterministic unit vector has $L^2$ norm bounded by $c_H s_h,c_K s_h,c_T s_h$, respectively.

**Next physical pin.** Let $L'\ge3$ be the next actual elementary odd pin at compatible periods, $C'= L'^3(L'^2-1)/8, \gamma'=\min(1,1/(4LC'))$. At mass zero the reference energy in `coarse_lift_reference` §5 gives $\operatorname{Re}D_\#\ge W_c(V)/(2L)$; the next physical block Poincaré inequality gives $\operatorname{Re}(D_\#+Q'^TQ')\ge\gamma' I$. The shift to mass $m$ costs at most $L|m|/(2\gamma^2)$ by the two reference resolvent bounds. For $|m|\le\min(\gamma,\gamma'\gamma^2/L)$ and $c_Ks_h\le\gamma'/4$, the complete conditional estimate $\|D_{\rm out}-D_\#\|\le c_Ks_h$ proves

$$
\operatorname{Re}(D_{\rm out}(V,m)+Q'(V)^TQ'(V))\ge(\gamma'/4)I.       \tag{5}
$$

Here $Q'$ is the next genuine pin and the generated operator is the conditional average, with the original factor $L$. No signature or scalar factor has been taken from an independently normalized slice.

**Mixed canonical quartet.** At every retained site $X$ choose one retained unit coordinate $v$ in one spin/color and $\psi=R_\#Q_\#^Tv$. The flat-reference nonembedded lower has the same proof at this curved lift. Indeed all internal links of $U^\#$ equal identity and $Q_\#$ is the normalized within-cell constant average of the $L^4$ sites. In each cell $o$, at $o+e_1+e_2$ no root is adjacent and the equation $D_W\psi=Q_\#^T(v-Q_\#\psi)$ implies $\|v-Q_\#\psi\|\le11L^2\|\psi_n\|$, where $n$ denotes nonembedded sites. At $o\pm e_1$ only $o$ is an adjacent root, via an identity spatial link. The two complementary Wilson spin projectors applied to the root part then each have norm at most $22\|\psi_n\|$. Thus $\|\psi\|\le45\|\psi_n\|$ while $\|M_\#\|\le10, \|M_\#\psi\|=1$, so $\|\psi_n\|\ge1/450$. No color commutation was used outside the cells.

With $a=\log(1+\gamma/16)$, conjugation by the cell-distance exponential perturbs only eight unitary shifts, by $8(e^a-1)=\gamma/2$. The bare compact inverse bound gives the cell tail $2e^{-ad}/\gamma$ also at $U^\#(V)$. Choose $R_0$ with $(2/\gamma)^2\sum_{d>R_0}(2d+1)^4e^{-2ad}\le 900^{-2}$. Within $R_0$ cells of $X$ at least one nonembedded fine row $y,\alpha,c$ of $H_\#v$ has magnitude at least

$$
 b=\sqrt L/[900\sqrt{12L^4(2R_0+1)^4}]>0.                               \tag{6}
$$

Pair the chosen row spin and column spin by the real quaternionic $B_f,B_c$, preserving the site and color. For each of the three fine row colors, the associated two-by-two reference minor has determinant $|f_c|^2+|d_c|^2$ in these oriented paired bases, since adjoint links are real and $B$ acts on spin alone. The transition to canonical ordered coordinates has one common sign for all three colors. Their signed sum has magnitude at least $b^2$.

The original nonembedded fine-source site carries independent root-fixed Haar rotations in the joint forest representation. Let $\alpha,\alpha'$ denote its two spin coordinates, choose the same fine source color for both, and let $i,j$ be the paired retained slots at $X$. With sources ordered $\eta\eta\chi\chi$, the actual coefficient of the normalized logarithm is

$$
 q_X=\tfrac13\left[\operatorname{Cov}_{\nu_V}
  \left(\sum_c T_{f,y\alpha c,y\alpha' c},K_{ij}\right)
 -E_{\nu_V}\sum_c(H_{y\alpha c,i}H_{y\alpha' c,j}
                    -H_{y\alpha c,j}H_{y\alpha' c,i})\right].          \tag{7}
$$

The Haar second moment gives the factor $1/3$ and the single-Haar mean makes the mixed first moment zero. The covariance in (7) is bilinear. Its absolute value is at most $3c_Tc_Ks_h^2$ by centered $L^2$ Cauchy–Schwarz. Each of the six mixed products differs in expectation from its deterministic product by at most $2H_{\max}c_Hs_h$, by expanding the difference before taking expectation. Thus

$$
 c_Tc_Ks_h^2+4H_{\max}c_Hs_h\le b^2/6
 \quad\Longrightarrow\quad |q_X|\ge b^2/6.                            \tag{8}
$$

This holds for the full admitted bare mass range even when (5) is not invoked. The selected physical canonical slots may depend on $V,X,m$ and the period; their fine source location is always within $R_0$ coarse cells of the selected retained site. For a gauge transform of an invariant target the proof at the transformed lift still uses its actual internal identity, adjoint-real links, and componentwise $L^2$ estimates from the invariant chord bound, so the existence of a canonical spin/color choice requires no basis-invariance assumption on a fixed quartic component.

For each fixed bound on $h$, choose $w_0>0$ so the limiting right side of (4), evaluated at $w_0$, strictly satisfies the desired tests (5),(8); then one $\beta_0$ works at all $w\le w_0, \beta\ge\beta_0$ and all eligible volumes. This gives genuine noncommuting and spatially varying examples. For instance take directions 1,2 as $A(X_1),c+s\mathbf j$, with $A(X_1)=c+s\mathbf i$ for even $X_1$ and $A(X_1)=I$ for odd $X_1$, other links identity, on an even first period, $c^2+s^2=1, c,s>0$. The only curved face is the 12 orientation and its commutator has scalar part $1-2s^4$ at even roots and $1$ at odd roots. The two different gauge-invariant face chords are $2s^2$ and zero. Its translation stabilizer has index at most two. Rational pairs arbitrarily close to identity arise from $c=(1-t^2)/(1+t^2),s=2t/(1+t^2)$ with rational $t>0$. To lie on the stated Healthy stage additionally require the actual threshold to exceed $2s^2$; it may depend on $\beta$. This last condition is unnecessary to the entropy estimate. The homogeneous three-axis irreducible templates in the curved frame construction instead have $h=1$.

The quartic lower is for the actual canonical $F=I$ component; all spectator sources can be retained before coefficient extraction. With positive original source weights the absolute weighted lower is multiplied by those four weights. A nonlinear Ward family, arbitrary retained interaction, uniform control over changing calendars, or a complex locality norm does not follow from (2)–(8). The companion analytic moving-chart result uses its own scalar-chart hypotheses. Neither this theorem nor that companion substitutes a November Dirac Offer for the actual conditionally generated coefficient.


## 4. A contact at a positive density of roots for arbitrary weakly curved targets

This statement drops translation symmetry altogether. We prove a positive fraction of canonical contact lower bounds on the full real class $\max_f d(V_f,I)\le w_0$; (5) is still restricted to the preceding class. Write
$\bar s^2=N_c^{-1}\sum_X E_{\nu_V}\epsilon_X^2$. Each fine face can occur in the prescribed rectangular collars of at most $N_P$ roots: the relative coordinate of its anchor and fine orientation range over at most $N_P$ possibilities and each determines the coarse root. Each positive coarse bond is incident to at most two root lists. Thus
$\sum_X P_X^2\le N_P\sum_f d(U_f,I)^2$ and
$\sum_X N_X^2\le2\sum_b d(V_b,P_b)^2$.
Apply (2) and Minkowski in the product of the uniform root measure and the actual posterior to obtain

$$
 \bar s\le s_{\rm av}:=\min\{2,\ 2[A\sqrt{2N_PL^4 E_*}+\sqrt{4L^4 E_*/p}]\}.
 \tag{9}
$$

For a random rectangular matrix $Z$ use $|Z|_2=(E_{\nu_V}\|Z\|_{\rm HS}^2/N_c)^{1/2}$, with the (unnormalized) Hilbert–Schmidt norm on the original physical spin/color spaces. Put $d_f=12L^4$. On each real configuration, the $X$ row block of $\Delta Q$ has rank at most 12 and op norm at most $\ell\epsilon_X$. For $\Delta M$, each of its eight Wilson shifts restricted to output cell $X$ has op norm at most $\epsilon_X$: shift permutes the input fine sites, the spin projector is contractive and every output-link defect is incident to $X$. The $Q$-Gram difference is within the cell and has op norm at most $2\ell\epsilon_X$ by the two contractions. The full row block therefore has rank at most $d_f$ and op norm at most $c_M\epsilon_X$. Sum the squared Hilbert–Schmidt norms of the disjoint output row blocks. Transposition preserves this norm on the real $Q$ matrices. Consequently

$$
 |\Delta Q|_2=|\Delta Q^T|_2\le\sqrt{12}\ell\bar s,\qquad
 |\Delta M|_2\le \sqrt{d_f}\,c_M\bar s.
$$

Apply the exact two identities of §3 and the resolvent difference, pointwise, with
$\|ABC\|_{\rm HS}\le\|A\|_{\rm op}\|B\|_{\rm HS}\|C\|_{\rm op}$, then Minkowski. All outside factors are pointwise bounded by the compact inverse and $Q$ bounds. The three resulting bounds are
$|\Delta H|_2\le\sqrt{d_f}c_H\bar s$,
$|\Delta K|_2\le\sqrt{d_f}c_K\bar s$ and
$|\Delta T_f|_2\le\sqrt{d_f}c_T\bar s$.
This counts every row and column of the actual correlated kernels.

At each root $X$ make a deterministic choice of the reference minor in (6) for the given $V$. Equation (6) used only the lifted within-cell identity, so these choices exist on this entire class. Put $M_0=(2R_0+1)^4$. In the joint measure of $X$ and the physical posterior, any selected $\Delta K_{ij}$ and each selected $\Delta H$ entry has scalar $L^2$ norm at most $|\Delta K|_2$ and $|\Delta H|_2$ respectively: the retained column carries $X$, so for a fixed slot in the list no matrix entry is selected twice. For each fixed color, a selected $\Delta T_f$ entry may recur, but its fine site $y(X)$ lies within $R_0$ coarse cells of $X$. Any such entry can be selected at most $M_0$ times. Its joint $L^2$ norm costs at most $\sqrt{M_0}|\Delta T_f|_2$. Centering each variable in the posterior at its own fixed $X$ is contractive; in particular comparison to the deterministic reference value at that $X$ gives the same upper bounds for centered $T_f,K$. For the covariance in (7), take absolute values at each $X$, then use Cauchy–Schwarz on the product root/posterior space and sum the three colors. For the six mixed products use the absolute pointwise bound $H_{\max}$ for each undifferenced entry and the joint $L^2$ estimate for its partner. The factor $1/3$ in (7) gives exactly

$$
 \frac1{N_c}\sum_X|q_X-q_X^\#|
 \le \sqrt{M_0}\,d_f c_Tc_K s_{\rm av}^2
      +4H_{\max}\sqrt{d_f}c_H s_{\rm av},                           \tag{10}
$$

where $q_X^\#$ is the deterministic mixed minor with the Haar signs and factor $1/3$; in particular $|q_X^\#|\ge b^2/3$ for every root. If the right side of (10) is at most $b^2/12$, at most half the roots have discrepancy strictly greater than $b^2/6$. Consequently at least half have an actual coefficient $|q_X|\ge b^2/6$. This holds on all sufficiently small-curvature real backgrounds at all sufficiently large $\beta$, uniformly in the volume at fixed geometry. The existence thresholds are explicit from (2), (6), (9), (10). In particular no bound on the translation orbit index is needed in this conclusion. This averaging step gives neither a pointwise error bound at a specified root nor an operator-norm estimate for arbitrary nonperiodic $V$.

## Reproduction and extent of checks

The following Python block is executable with Python 3 and SymPy. It checks the exact polynomial slack in (1), both plaquette traces for the nonuniform two-period pattern, the coarse orbit multiplicities for one finite four-dimensional fixture, and the maximal anchor multiplicity used in (10). The finite fixture checks counting and the symbolic identities; the original thermodynamic bounds are the hand proofs above.

```python
from collections import Counter
from itertools import product
import sympy as sp

d, w, L, p, D = sp.symbols("d w L p D", positive=True)
C = L + 4*D
lhs = 3*(w+4*d)**2 + 2*p*(C*d+D*w)**2/L**4
rhs = 2*(48+2*p*C**2/L**4)*d**2 + (6+4*p*D**2/L**4)*w**2
slack = 3*(w-4*d)**2 + 2*p*(C*d-D*w)**2/L**4
assert sp.expand(rhs-lhs-slack) == 0

t = sp.symbols("t", real=True)
c, s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
A = sp.diag(c+sp.I*s, c-sp.I*s)
B = sp.Matrix([[c, s], [-s, c]])
for J, trace in ((A, 1-2*s**4), (sp.eye(2), 1)):
    assert sp.factor(sp.trace(J*B*J.inv()*B.inv())/2-trace) == 0

n = 6
sites = list(product(range(n), repeat=4))
cosets = Counter(x[0] % 2 for x in sites)
assert sorted(cosets.values()) == [len(sites)//2]*2
R = 1
offsets = list(product(range(-R, R+1), repeat=4))
hits = Counter(tuple((a+b)%n for a,b in zip(x,z)) for x in sites for z in offsets)
assert set(hits.values()) == {(2*R+1)**4}
print("entropy slack, two curved/flat traces, two translation orbits, 1296 anchor counts: OK")
```

From this note's directory, the embedded verification can be replayed as follows.

```sh
sed -n '/^```python$/,/^```$/{ /^```/d; p; }' actual_curved_periodic_entropy.md | python3 -I -B
```
