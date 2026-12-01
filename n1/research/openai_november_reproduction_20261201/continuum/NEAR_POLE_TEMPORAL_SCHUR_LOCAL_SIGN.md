# Near-pole signed Schur reduction and a true local-column bound

This uses the actual adjoint Wilson–Majorana regulator, its original
AP seam, and \(\beta_N=(4/K)\log N\). The coordinate elimination of
[PR #268 at 3c743be2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3c743be2/n1/research/openai_november_reproduction_20261201/majorana_elimination/coordinate_decimation.md)
retains a 4D grid of isolated sites. Here a different, temporal-only
exact elimination trades a larger retained set for stronger **exact**
time locality and an original signed-transfer comparison. The final
localized hypothesis below is not proven for typical near-pole fields.

## 1. Time-slab elimination exactly isolates the conditional sign

Retain entire spatial slices \(R\), with spacings \(h_j\le h\).
Eliminate the interiors \(E\). The Wilson block \(D_{EE}\) is
a direct sum of open temporal slabs, each retaining all the original
spatial links. The scalar covariant-norm comparison on the temporal
line gives gap
\[
 \operatorname{Re}D_{EE}\succeq
 \bigl(m+1-\cos(\pi/h)\bigr)I.
\]
This is the first eigenvalue of the path with Dirichlet endpoints
one spacing apart; dropping spatial nonnegative terms is legitimate.
This requires \(m+1-\cos(\pi/h)>0\). In particular \(h=3\) works on the original cap, and the same bound applies for \(h\) of order \(\sqrt{\beta}\) small enough at \(m=-b/\beta\).
This direct-sum estimate works with nonequal spacings and no 4D
period tiling. The physical AP sign can be moved to a retained
boundary bond by the usual spin gauge; no eliminated interval
winds. Its oriented Pfaffian factor is positive by accretivity and
agrees for AP/P temporal spins. Charge and \(\gamma_5\) symmetries
are inherited by the retained Schur matrix
\[
 Q=D_{RR}-D_{RE}D_{EE}^{-1}D_{ER}.
\]
It is exactly nearest-neighbor in the *retained time ordering* with
retained slice blocks; spatial locality is quantitative from the
fast slab gap, not finite range on the slice. In the fixed Berezin
ordering \(\operatorname{Pf}(CD)=p_E\,\operatorname{Pf}(C_RQ)\)
with the original normalization and \(p_E>0\). Thus all sign changes
are in Q. The complete physical \(\theta=0\) thermal
trace of the retained-source observables is the original transfer
grouped in the corresponding \(T^{h_j}\) pieces; deleting or
conjugating the gauge insertions is neither necessary nor allowed.

In the source polynomial, two eliminated rows in different fast slabs
have vanishing direct fast contraction **identically on every
gauge field**. Hence that part is exactly zero after division by the
actual signed \(Z\), even on a singular retained chart. The assertion
holds for any source degrees by the exact Gaussian fast
contractions, but retains all induced source shifts and same-slab
contacts. It also holds for the direct fast part of the
\(\pm i\eta\gamma_5\) valence resolvents (whose fast gap has the same
real lower bound), without identifying their retained resolvents
with the original physical transfer. The valence coarse term remains.

## 2. General exact sign majorant on a localized coarse form

Take a uniform odd h dividing N for this transfer comparison
(one may choose \(h=3\) on all original 3-divisible N).
For a **fixed**, gauge-independent subset \(S\) of spatial locations
on a retained slice, let \(P_S\) be their spin-color-identity
projection, repeated on every retained slice. Write \(\mathcal A_S\)
for the original gauge event
\[
              \operatorname{Re} Q\succeq-\delta P_S .                 \tag{1}
\]
The form uses the exact Schur Q and the original AP seam. This is a
conditions gate on actual fields, not a statement of their probability.
For any \(t\ge2\delta\) the original fine Wilson action with a real
mass increase t only on these retained columns has the exact Schur
\(Q+tP_S\), and the eliminated factor is unchanged. The naive
singular-value monotonicity
\((Q+tP_S)^*(Q+tP_S)\succeq Q^*Q\) is **false in general**, because
\(P_S\) need not commute with Q. The correct majorant instead uses
the block determinant at S.

Indeed decompose the retained coordinates into the marked S and its
complement C. By (1), \(\operatorname{Re}Q_{CC}\succeq0\); if necessary
add \(\epsilon I_R\) temporarily and send \(\epsilon\downarrow0\).
This makes the complement invertible and its oriented Pfaffian
positive. Its new Schur \(Q^\mathrm{loc}\) on S has
\(\operatorname{Re}Q^\mathrm{loc}\succeq-\delta I_S\):
for a fixed S-vector x use the exact harmonic complement y that
annihilates the complementary component; then the full quadratic
pairing equals the local Schur pairing and \(P_S(x,y)=(x,0)\).
Thus the further mass shift is scalar on all the remaining variables,
and
\[
 (Q^\mathrm{loc}+tI_S)^*(Q^\mathrm{loc}+tI_S)
     -(Q^\mathrm{loc})^*Q^\mathrm{loc}
 \succeq t(t-2\delta) I_S .
\]
Singular-value min–max gives pointwise
\[
              |p(m;U)|\le p_{\rm lift}(m,t,S;U)
                 \quad(U\in\mathcal A_S).
\]
The lifted orientation is positive there by accretivity and
continuation after the harmless \(\epsilon\) regularization. No
divided cofactor is used on a singular chart. The key issue is
what to do with the **outside** of \(\mathcal A_S\), where this
lift is not necessarily pointwise positive.

## 3. A denominator-relative theorem when a fixed shift cures all fields

A clean conclusion uses a field-independent global form comparison:
assume (1) for **every** original gauge field, with the same S and
\(\delta\). Let \(Z_{\rm lift}\) be the actual signed partition of
the above fine Wilson mass deformation. In the original
kinetic-centered \(L=K^{1/2} A K^{1/2}\) frame the canonical mass
variation is confined to one fermion mass slice in each block of h.
Its spatial one-particle occupation matrix changes by \(tP_{S,\rm can}\);
the skew pure-pair factor is unchanged. For \(m\) on the admitted
negative cap the original B matrix has \(B\ge\alpha I\) with
\(\alpha>0\) independent of volume. Under complementary-occupation
identification the middle density is \(\Gamma(B^T)\). Congruence by
\(B^{-T/2}\) shows that at most \(6|S|\) one-particle eigenvalues
are different from 1 and all are between 1 and \(1+t/\alpha\).
Their exterior products, multiplied by the same pair congruence,
yield
\[
 L\preceq L_{\rm lift}\preceq
          (1+t/\alpha)^{6|S|} L .
\]
For odd h the exact lifted thermal trace is
\(\operatorname{Tr}[L^{(h-1)/2}L_{\rm lift}L^{(h-1)/2}]^{N/h}\),
by cyclicity of the original periodic-in-h mass schedule;
the traced transfer factor is positive. Congruence and eigenvalue
min–max, not comparison of noncommuting powers, now give
\[
 1\le Z_{\rm lift}/Z\le
         (1+t/\alpha)^{6|S|N/h}.
\]
Since the assumption makes the lift nonnegative on the **whole**
gauge integration domain, the pointwise majorant yields the
actual denominator-relative bound
\[
 \int |p|e^{-S_W}/Z\ \le\ (1+t/\alpha)^{6|S|N/h}.                      \tag{2}
\]
Without that whole-domain condition one can still bound
\(\int_{\mathcal A_S}|p|\) by the *absolute* or event-restricted
lift and derive (2) with an additional signed-complement defect:
\[
 \frac{\int_{\mathcal A_S}|p|e^{-S_W}}{Z}
 \le (1+t/\alpha)^{6|S|N/h}
       +\frac{\int_{\mathcal A_S^c}(-p_{\rm lift})_+e^{-S_W}}{Z}.
 \tag{3}
\]
Equation (3) is exact and shows why replacing an event-restricted
normalization by the signed lifted partition without checking its
negative complement is invalid. A sharp bound for that defect and
field-adapted column sets is still missing at the near pole. For
example (2) would pay only \(O(|S|N/\beta)\) in log ratio if
\(t=O(h/\beta)\), so a finite number of fixed columns would
suffice for high-filter rates at \(\eta\beta\to\infty\).
It is not demonstrated that a fixed finite cover of columns
captures the actual bad sector with negligible complement.

## 4. The presently unconditional but volume-lossy version

Take S to be **all** spatial locations. For any vector u with
retained restriction x, along each temporal interval use the
triangle and Cauchy–Schwarz bounds for norms transported from
its left retained endpoint. Sum to get
\[
 \|u\|^2\le2h\|x\|^2+4h^2\langle u,Wu\rangle,
 \quad W=\operatorname{Re}D_W(0).
\]
For fixed x choose the exact fast harmonic extension. Its
quadratic pairing equals the coarse Q pairing, so if
\(4h^2|m|\le1\), the all-field form
\(\operatorname{Re}Q\succeq-2h|m|I\) follows, even though
a direct norm bound on the extension can cost extra powers of h.
Take \(t=4h|m|\). Then (2) gives the unconditional actual
signed comparison
\[
 \int |p| e^{-S_W}/Z
 \le (1+4h|m|/\alpha)^{6V/h}
 \le e^{24V|m|/\alpha}.
\]
At \(m=-b/\beta\) this is weaker than #53's existing
\(e^{O(V\beta^{-3/2}(1+\log\beta)^2)}\) normalization and does
not justify any near-pole propagation claim. Its value is the
precise local-column geometry and the signed complement in
(3), where a new nonextensive estimate would improve that
barrier. Exact finite-fast sign factors by themselves do not.

### Why a deterministic finite set of columns cannot prove (2) on all fields

There is an exact native flat-field obstruction. Use a constant
temporal adjoint rotation whose charged eigenline cancels the AP
momentum \(p_0=\pi/N\); its fundamental lift is a permitted
periodic constant link, with all other links identity. On the
zero-spatial-momentum covariantly constant charged sector the
scalar Wilson denominator is \(a=1+m\), and the two
\(\gamma_0\) spin orientations are opposite *one-way* nearest
time chains. Eliminate an interval of h−1 sites. The exact
effective directed hop is \(a^{-(h-1)}\), so the covariantly
constant retained vector \(x\), of unit norm, obeys
\[
 Qx=Q^\dagger x
       =\bigl(a-a^{-(h-1)}\bigr)x
       =(-h|m|+O_h(m^2))x.
\]
This includes the physical AP closing sign through the charged
covariant phase. For fixed h, \(\|\operatorname{Re}Q\|\le C_h\)
uniformly by the fixed fast gap. Set \(z=(I-P_S)x\) and
\(f=\|P_Sx\|^2=|S|/N^3\). Then exactly
\[
 \langle z,\operatorname{Re}Q z\rangle=
 (a-a^{-(h-1)})(1-2f)
          +\langle P_Sx,\operatorname{Re}Q P_Sx\rangle .
\]
At \(m=-b/\beta\) this is strictly negative
for \(|S|=o(N^3/\beta)\). Since \(P_Sz=0\),
(1) cannot hold on all gauge fields for such a deterministic S,
regardless of the choice of \(\delta\). This is not a negative
measure claim: it only forces an actual probabilistic treatment
of the complement in (3) if the local-column route is used.

For the complete original two-source smooth high filter supported
on the gate itself, the earlier same-stencil Chebyshev norm estimate
\(\|1_{X}H(H^2+\eta^2)^{-1}\gamma_5 1_Y\|
 \le C\eta^{-1}e^{-c\eta\,d(X,Y)}\) (for \(0<\eta\le1\))
and (3) now give an actual coupled denominator bound:
\[
 |\mathcal H_{\mathcal A_S,\eta}|
 \le C_{J,L}\eta^{-1}e^{-c\eta d}
 \left[(1+t/\alpha)^{6|S|N/h}
 +Z^{-1}\int_{\mathcal A_S^c}(-p_{\rm lift})_+e^{-S_W}\right].
\]
The complete electric/magnetic row norms occur in \(C_{J,L}\);
the support sets retain their actual time splits and AP period.
This is an exact inequality with the original denominator, not
a normalized conditional probability. For fixed \(|S|\) and
\(\eta\beta\to\infty\), the first term is harmless at \(d=N/3\).
The second term, and the filtered contribution outside the gate,
remain open near \(b_{\rm pole}\).

## 5. Local smoothness of the positive fast measure and residual kernel

For a fixed h (in particular h=3), put
\(\Delta=m+1-\cos(\pi/h)>0\). A change of one original
fundamental link changes the compressed fast Wilson matrix by
rank at most 24. Along a unit-speed link path, the exact logarithmic
derivative of its positive factor is
\(\frac12\operatorname{tr}(D_{EE}^{-1}\dot D_{EE})\),
bounded by \(C/\Delta\) uniformly in lattice size. Integrating
it yields uniform local log-Lipschitz control, including through
original coarse Pfaffian zeros. Thus the **distinct positive
reference measure** \(p_E e^{-S_W}dU\) has its one-link
conditional within \(O_\Delta(\beta^{-1/2})\) in total variation
of the pure Wilson conditional whenever its fixed-exterior
staple strength is at least \(\beta\). For proof, compare the
ratio \(p_E(U)/p_E(U_*)\) to 1 at the maximizing staple link
\(U_*\), use the log-Lipschitz estimate on the compact group
and the standard three-sphere conditional bound
\(E\,d(U,U_*)=O(\beta^{-1/2})\), then normalize the ratio.
This is not a conditional of the actual signed law, which
still multiplies the coarse Pfaffian.

For two link fields the exact difference of coarse kernels is
\[
 Q'-Q=
 [\,I,\ -D'_{RE}(D'_{EE})^{-1}\,]\,
 (D'-D)
 \binom{I}{-D_{EE}^{-1}D_{ER}}.
\]
Indeed the right harmonic extension annihilates the E row of D,
and the left factor annihilates the E column of \(D'\).
Consequently a one-link change produces a rank-at-most-24
coarse perturbation, exponentially localized from that link
by the fast inverse in each spatial direction, and with size
bounded by \(C(1+\Delta^{-1})^2\|D'-D\|\). The sign question
therefore moves to a quasi-local coarse matrix under a locally
smooth positive reference gauge law. Neither estimate controls
the additional **signed coarse weight** or the complement in
(3). For h growing at the mass scale, the local constants need
not remain bounded; the TV assertion with a uniform constant
is made only for fixed h.
