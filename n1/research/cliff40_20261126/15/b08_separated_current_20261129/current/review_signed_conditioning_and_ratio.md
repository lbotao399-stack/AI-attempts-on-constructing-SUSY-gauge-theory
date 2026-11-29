# Distinct review of signed conditioning and the actual quotient

29 November 2026, Asia/Shanghai. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/relative_current`. Human owner: Li Botao. Task `cliff40-15`,
Issue 149, pull request 166. Scientific input:
`a1045ef91d6461db42e1b38ee3d5e332fe348456`.

The reviewer did not author either reviewed theorem. The reviewer
contributed to the separate full-current inverse locality manuscript;
that manuscript is therefore excluded from this distinct review. Its
three accompanying algebra checks are author-side verification, with
the independent locality review supplied by `/root/signed_conditioning`.

## 1. Frozen targets and decision

| Reviewed manuscript | SHA-256 |
|---|---|
| `conditioning/signed_mass_full_current.md` | `f239eaa4b836180fd586d0df635bbf8649cca1afd7ad05076097a08638f5ea8b` |
| `ward/actual_unmarked_ratio_growth.md` | `f4a8fb719e8a1b9f24e40f6d77fddbcf6e4b54865cb46cb55235daeb1d0aabc4` |

**Decision:** both theorems pass within their displayed parameter
domains and scope. The signed theorem proves complete current
coercivity on its stated negative-mass interval. The quotient theorem
proves actual divergence of the factor left in the earlier absolute
estimate at zero bare mass. Neither statement supplies the original
separated Ward numerator signs or an admissible tuned mass. This review
assigns no credit and changes no criterion or assessment.

## 2. Signed conditioning: the original source probability applies

The inherited conditional theorem begins with **any** complex polynomial
of bounded degree in each link's quaternion entries. Its constant is
independent of those coefficients. The occupancy event itself, rather
than merely an eigenvalue event, obeys the stated absolute-source bound.
The continuation in `historical_local_gauge_marginal.md`, section 1,
explicitly records both implications used in the new proof.

The degree calculation retains the complete Majorana and current source:

\[
12\text{ endpoint bilinears}\times2
+1\text{ first clover factor}+1\text{ second clover factor}=26.
\]

Each original plaquette visits a chosen bond at most once at the
admitted periods. Summation over sites, color and all output spinors
changes only coefficients. The same degree bound therefore applies to
the complete two-current polynomial paired with any full test spinor,
the squared-row-weighted vacuum polynomial, and the scalar-curvature-
weighted vacuum polynomial. No dimension-dependent union bound is used.

The good event implies

\[
\operatorname{Re}D_W(m)>uI+mI\ge\frac u2I.
\]

Continuation in mass to the positive leading Pfaffian coefficient fixes
its original orientation as positive on this entire event. Source
conditioning of the vacuum gives exactly

\[
0<(1-2\eta_N)Z_{\rm abs}\le Z_m\le Z_{\rm abs}.
\]

Positivity of the absolute normalization does not require a positive
Pfaffian at every field. At identity links, a free Dirac zero would
require every sine to vanish. The antiperiodic temporal momentum must
then be pi, when available, and contributes at least two to the Wilson
term. It cannot yield a zero in the stated mass cap. A Haar-open
neighborhood therefore has positive absolute vacuum integral.

## 3. Signed conditioning: the complete lower bound and normalization

The original hopping disk gives

\[
D_W^\dagger D_W
\le2(m+4)\operatorname{Re}D_W-m(m+8)I.
\]

For \(-u/2\le m\le0\), the good-event inequality
\(\operatorname{Re}D_W\ge-mI\) and \(m+8>0\) yield

\[
D_W^\dagger D_W
\le(3m+16)\operatorname{Re}D_W
\le16\operatorname{Re}D_W,
\qquad
\operatorname{Re}D_W^{-1}\ge\frac1{16}I.
\]

This is a congruence identity for the full nonnormal matrix. For the
nonnegative part of the interval, the inherited lower bound
\(1/(m+8)>1/16\) gives the same conclusion. Accretivity separately gives
\(\|D_W^{-1}\|\le2/u\).

For each full test spinor the complete current minor consequently has
good-field real part at least one sixteenth of its positive squared-row
source, and modulus at most \(2/u\) times that same source. Applying the
coefficient-uniform event first to the current polynomial and then to
the squared-row-weighted vacuum polynomial gives the coefficient

\[
\frac{1-\eta_N}{16}-\frac{2\eta_N}{u}
\ge\frac1{16}-\frac{u^2}{10400}-\frac{u}{325}
\ge\frac{617}{10400}>\frac1{32}.
\]

The intermediate good-field coefficient is positive before its good
integral is replaced by a lower bound. This order is essential and is
respected in the manuscript. The absolute vacuum law preserves the
original reflection and translations. Thus its full Clifford contact
reduces after integration to the scalar curvature contact, with the
pseudoscalar retained until that integration.

The physical-contact inequalities have the correct signed factors:

\[
\begin{aligned}
&(1-2\eta_N)\frac{Z_{\rm abs}}{Z_m}
\left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2\right\rangle_{\rm abs}
\\
&\quad\le
\left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2\right\rangle_m
\le\frac{Z_{\rm abs}}{Z_m}
\left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2\right\rangle_{\rm abs}.
\end{aligned}
\]

The clean inverse constant follows from the stronger direct absolute-
contact lower bound and \(Z_{\rm abs}/Z_m\ge1\). It does **not** require
discarding the factor \(1-2\eta_N\) in a physical-contact lower bound.
Combining the original degree-24 angular estimate with the factor
\(1/32\) gives exactly

\[
\operatorname{Re}
[\langle\chi(x)\chi(y)^T\rangle_m C]_{x,y}
\ge\frac3{\exp(1)\pi2^{36}49^4\beta}I.
\]

Congruence of the physical-contact-normalized inequality by the full
current inverse gives its disk of center \(16I\) and radius 16.
Expanding the square produces the manuscript's equation (22); no
normality or inverse at a singular gauge field is assumed.

## 4. Signed conditioning: the explicit running-coupling tail

The displayed constant reduces exactly to

\[
c_{26}^{-1}
=2^{254056}3^5 5^2\cdot7\cdot53^4
=335542704525\cdot2^{254056}.
\]

For \(N\ge c_{26}^{-2}\),

\[
\frac1{c_{26}}\le\sqrt N,\qquad
\log N\le\sqrt N,\qquad
R\le\sqrt N+1,
\qquad2R+2\le2\sqrt N+4<N.
\]

Also \(N>256\), \(\log N>5\), and

\[
\begin{aligned}
\eta_N
&=\exp\left[4\log N-\frac{(\log N)^2}{c_{26}^2}\right]\\
&\le\exp\left[-\frac{(\log N)^2}{2c_{26}^2}\right]
\le\frac{8c_{26}^4}{(\log N)^4}
\le\frac{c_{26}^2}{650(\log N)^2}.
\end{aligned}
\]

The final inequality uses
\((\log N)^2/c_{26}^2>25\cdot256>5200\).
All finite hypotheses are therefore satisfied on the displayed tail,
including the original mass cap. Substitution \(\beta=4\log N\)
changes the inverse coefficient from \(2^{36}\beta\) to
\(2^{38}\log N\). The theorem makes no assertion that this enormous
sufficient cutoff is already reached at \(N=36\).

## 5. Actual quotient: source, support and exact finite-period bound

The original readout is the full spatial sum with contraction
\(\operatorname{tr}(C\gamma_0\mathcal G)\). By cyclicity this is
\(\operatorname{tr}(\gamma_0\mathcal G C)\), so the complete current
contraction in the quotient manuscript has exactly the required charge
matrix and no missing spinor factor.

At zero mass the full background Pfaffian is nonnegative. On the good
event the entire Hermitian Wilson matrix obeys \(u\le|H|\le8\).
The degree-n residual in equation (1c) equals one at zero. Subtracting
it from one and dividing by its argument is therefore a polynomial of
degree \(n-1\), not a division by the original matrix spectrum. The
odd polynomial in H has range at most \(2n-1\), while its complete
error is exactly bounded by equation (1d).

For \(n=\lfloor N/6\rfloor\),

\[
2n-1<N/3,\qquad
\left\lfloor\frac N6\right\rfloor
\ge\frac{N-3}{6}\ge\frac N7
\quad(3\mid N,\ N\ge36).
\]

The clovers affect gauge coefficients but do not move the two fermion
sites. The polynomial block between those sites is consequently zero
with the original antiperiodic seam retained. The full source and full
inverse remain in the argument.

The two complete clover-row Hilbert--Schmidt norms have product at most
96, because

\[
\sum_j\operatorname{tr}_4
\bigl[\gamma(F^j)^\dagger\gamma(F^j)\bigr]
=4\sum_{j,\mu<\nu}(F^j_{\mu\nu})^2\le96.
\]

Trace Cauchy--Schwarz costs 96 for the entire spinor contraction, and
the original spatial sum costs \(N^3\). Applying the event theorem
to the **whole** current source gives the factor
\((1-\eta_N)^{-1}\). There is no additional signed-normalization loss
at zero mass. These facts give the coefficient \(192N^3/u\) in (1f).
Finally,

\[
\log\frac{8+u}{8-u}\ge\frac u4,
\qquad
\left(\frac{8-u}{8+u}\right)^{\lfloor N/6\rfloor}
\le\exp\left[-\frac{c_{26}N}{28\log N}\right].
\]

Every constant and support condition in the finite-period inequality
(1f) is therefore accounted for. The exact inherited
[strict physical Wronskian input](../../b08_physical_conditioning_20261128/shape/strict_physical_wronskian.md)
was independently read, Git blob
`34f54280596bfc1cf3ee0f00cae5a18413ee9939`, SHA-256
`7e1c4def2b2676ab96edc83b67eba417d3a1c075f677bc7faad03688cdf7b87f`.
Together with the complete nonnegative current spectrum, it proves
the strict \(c_2(N/3)>0\) needed to take the displayed reciprocals.

## 6. Actual quotient: the implication is exactly the claimed one

The unchanged positive transfer satisfies

\[
T^N\le\|T\|_{\rm kin}^2T^{N-2},
\qquad
\frac{\|T\|_{\rm kin}^2\operatorname{Tr}_{\rm phys}T^{N-2}}
{Z_Nc_2(N/3)}\ge\frac1{c_2(N/3)}.
\]

The explicit decay in (1f), or its inherited faster-than-every-power
consequence, proves the claimed divergence for every fixed power of N.
The old coefficient is reproduced exactly:

\[
1119744/16=69984,
\qquad
69984/192=729/2.
\]

Thus equations (4) and (4a) lower-bound the **previously computed upper
estimate**. They do not lower-bound the actual ordered remainder.
There is no inference about a tuned negative mass or either physical
numerator sign. This distinction is explicit in the reviewed text.

## 7. Verification boundary

The review checks the complete source-degree conditions, signed and
absolute normalizations, nonnormal matrix inequalities, finite-range
polynomial support, original readout contraction, exact constants and
the stated tail. It uses the immutable original model throughout.
No interacting finite-lattice integral was evaluated. The full-current
inverse locality theorem has its separate nonauthor review; the
whole-packet scoring decision is also separate.
