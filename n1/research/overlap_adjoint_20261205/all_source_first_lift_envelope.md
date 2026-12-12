# Complete first-lift source envelope and support-cardinality bounds

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305);
task overlap-adjoint-20261205; route adjoint_overlap; C14/C15 supplier.
Human operator: Li Botao (李博滔). Author: ChatGPT GPT-6 Astra Pro,
task agent /root/overlap_progress. Date: 12 December 2026, Asia/Shanghai.
Input main: 64c71169bc8e64d511c79e6a0814c296cbf57b78.
Output scope: this note and all_source_first_lift_envelope_check.py.
Independent analytical review is required. No score change is requested.

## 1. Exact input and the additional result

The first-lift body, its positive sign, the gap 1/156, and the retained-only
bound (3/2)^k were already proved. The additional estimate here bounds the
**joint complete original fine-source and retained-field polynomial** by
159^k times the exterior row volume. The original sources are inserted
before the fine Berezin integration. Their mixed terms and contact terms
are indispensable. The estimate holds through m=0 without dividing by
the original vacuum Pfaffian.

A second result supplies Definition E support-cardinality pieces for the
actual physical first lift on a complex-link tube around the **entire
original real collar**. The direct full-collar construction was suggested
by ChatGPT GPT-6 Astra Pro task agent /root/pending_pr_audit; its two
regrouping budgets below were calculated by /root/overlap_progress.
Independent review of that jointly developed extension is assigned to
/root. The older
first_lift_local_action.md supplies decay in path length. Decay in the
diameter of balls alone does not bound a sum weighted by exp(a|S|) in four
dimensions. Section 5 uses the full regrouping lemma to supply that
stronger norm, retaining its entire support tail.

All local source inputs below are read at the stated input main.

| Input | Exact Git blob | Statement used |
|---|---|---|
| [uv20_exact_blocking.md](uv20_exact_blocking.md) | f1c9be16f985bef85869c7c86f04981537aa3ca4 | Original 81-site root tree, normalized physical kernel, all-source integration |
| [donor334-first-lift-review.md](donor334-first-lift-review.md) | d0bd21d8692ef4d1de681883eb755b874efed6f1 | Full real collar gap, positive lifted Pfaffian, retained-only bound |
| [overlap334-gap-review.md](overlap334-gap-review.md) | 1b396bd3aaa4aadceb57264674a95232204ae472 | Original full fundamental collar, fine gap and norm, physical first-lift bound |
| [first_lift_local_action.md](first_lift_local_action.md) | df0b6e1aa5025dd0c342fb6d0e286055647459f2 | Contraction of 1-L_m/2; previous path-length result |
| [claude_donor_transfer/shop_inputs.md](claude_donor_transfer/shop_inputs.md) | 702c4a357e063353c57ee7f4bc1b8eb57e514b17 | Definition E, Lemmas A, B and C, original source declarations |
| [claude_donor_transfer/all_level_complex_link_tube_exact.md](claude_donor_transfer/all_level_complex_link_tube_exact.md) | 39b8b77a3fb4b2320bfddb5720c1f2ca22af16e1 | Prior independent forward/backward matrix construction |
| [claude_donor_transfer/all_level_restricted_polymer_exact.md](claude_donor_transfer/all_level_restricted_polymer_exact.md) | d864c50b17513bffbb069c867f52168bb0f0a515 | Prior restricted support-cardinality argument; the stronger full-collar budget below is recalculated |

The November source hierarchy and exact declaration links are those
decoded in shop_inputs.md, pinned to the chiral source
986dd35e0c0c930b90b0cd5886fb066ff7126be0. Only its proved route Definition E
and regrouping estimates are used here. The donor's gauge-color directions
are not identified with arbitrary physical fermion source words.

Use the original C on the fine space and the original C' on the coarse
space, as in donor334-first-lift-review.md and first_lift_local_action.md.
Both are unchanged unit charge matrices. Thus C' here does **not** denote
the rescaled matrix called C'=3C in b085_local_mass_insertion.md. The physical
coarse skew precision is 3C'D'_m. All four spinor and all three adjoint
color coordinates are retained at every site.

## 2. Coisometry, physical normalization and full Gaussian identity

Each cell is 3X+{0,1,2}^4. The increasing-coordinate tree transports each
of its 81 complete spinors to 3X with coefficient 1/9. Its path length is
at most eight. Distinct cells have disjoint fine coordinates. Each real
adjoint transport is orthogonal and spin-independent. Consequently

\[
 QQ^T=81(1/9)^2\,1=1,\qquad Q^T=Q^\dagger,\qquad
 QC^{-1}Q^T=(C')^{-1},\qquad CQ^T=Q^TC'.
\tag{1}
\]

These are identities on the full fine and coarse spaces. Since
\(\lambda=a^{3/2}\lambda_{\mathrm{physical}}\), the coarse field at spacing
\(3a\) has mean

\[
 \frac{Q\lambda}{\sqrt3}
 =\frac1{9\sqrt3}\sum_{x\in\mathrm{cell}(X)}
       \operatorname{Ad}(U_{3X\leftarrow x})\lambda_x
 =\frac{3^{3/2}}{81}\sum_{x\in\mathrm{cell}(X)}
       \operatorname{Ad}(U_{3X\leftarrow x})\lambda_x .
\tag{2}
\]

The original plus Gaussian and the exact normalized kernel are

\[
 \exp(\lambda^TCD_m\lambda/2),\qquad
 K=3^{-6V_c}\exp\!\left[
  \frac32(\chi-Q\lambda/\sqrt3)^TC'
               (\chi-Q\lambda/\sqrt3)\right].
\tag{3}
\]

There are \(12V_c\) retained Grassmann coordinates, so

\[
 \int d\chi\,K
 =3^{-6V_c}\operatorname{Pf}(3C')
 =3^{-6V_c}3^{6V_c}=1.
\tag{4}
\]

Use the existing first-lift matrices
\(L_m=D_m+Q^TQ\), \(G_m=L_m^{-1}\), and
\(D'_m=1-QG_mQ^T\). The source \(\eta\) contains **every original fine
Grassmann tag**, in the original ordering. The mixed linear term before
integration is
\((\eta+\sqrt3 Q^TC'\chi)^T\lambda\). Completing the full square gives

\[
\begin{aligned}
 &\int d\lambda\,K
       \exp(\lambda^TCD_m\lambda/2+\eta^T\lambda)\\
 &\quad =
 3^{-6V_c}\operatorname{Pf}(CL_m)
 \exp\!\left[
  \frac32\chi^TC'D'_m\chi
  +\sqrt3\,\eta^TG_mQ^T\chi
  +\frac12\eta^TG_mC^{-1}\eta
 \right].
\end{aligned}
\tag{5}
\]

The signs use left-placed odd sources and the original positive quadratic
exponent. For prescribed original source rows \(F\), replacing
\(\eta^T\lambda\) by \(\eta^TF\lambda\) replaces the mixed matrix by
\(FG_mQ^T\) and the contact matrix by \(FG_mC^{-1}F^T\). Gauge-dependent
rows remain inside the gauge fiber.

Equation (5) retains all source grades, every \(\chi\) coordinate, and
every mixed term. Differentiation produces every original polynomial
insertion before the remaining integrations. In particular, at a field
with \(\operatorname{Pf}(CD_0)=0\), its completely saturated original-source
coefficient is still

\[
 3^{-6V_c}\exp(3\chi^TC'\chi/2),\qquad
 \int d\chi\,3^{-6V_c}\exp(3\chi^TC'\chi/2)=1.
\tag{6}
\]

This follows directly by taking the top \(\eta\) coefficient before the
fine integration in (3). The original fine dimension \(12|\Lambda|\)
is divisible by four, fixing the saturation sign to plus. The scalar
\(3^{-6V_c}\) cannot be omitted.

## 3. The joint 159 bound on the full admitted real collar

The cited collar proof gives, for \(0\le m\le1\),

\[
 \operatorname{Re}L_m\ge
  \left[m+\frac{1-m}{156}\right]1\ge\frac1{156}1,
 \qquad D_m^\dagger D_m\le\operatorname{Re}D_m,
 \qquad \|G_m\|\le156 .
\tag{7}
\]

Its rational margin is \(23/164736>0\); the physical tree-gradient
error is \(\sqrt{56}/60<1/8\). These inputs hold on the original full
admitted real collar, including the massless endpoint.

For an arbitrary complete coarse vector \(u\), put \(v=G_mQ^Tu\).
This is only a vector used to evaluate the original operator, and
\(Qv=(1-D'_m)u\). Accretivity gives

\[
 \frac1{156}\|v\|^2
 \le\operatorname{Re}\langle v,L_mv\rangle
 =\operatorname{Re}\langle Qv,u\rangle,\qquad
 \|Qv\|^2\le\operatorname{Re}\langle Qv,u\rangle .
\tag{8}
\]

The second inequality implies \(\|Qv\|\le\|u\|\), and the first therefore
gives

\[
 \boxed{\ \|G_mQ^T\|\le\sqrt{156}\ }.
\tag{9}
\]

Also \(D_mv=Q^TD'_mu\). Equations (1) and (7) imply

\[
\begin{aligned}
 \|D'_mu\|^2+\|(1-D'_m)u\|^2
 &\le\operatorname{Re}\langle (1-D'_m)u,u\rangle,\\
 2\|D'_mu\|^2&\le\operatorname{Re}\langle u,D'_mu\rangle,\\
 \|D'_m\|&\le\frac12 .
\end{aligned}
\tag{10}
\]

This proof does not use \(D_m^{-1}\) and is valid at original zero modes.

In the literal order \((\chi,\eta)\), the complete skew quadratic matrix
in (5) is

\[
 \begin{pmatrix}
 3C'D'_m&-\sqrt3\,(G_mQ^T)^T\\
 \sqrt3\,G_mQ^T&G_mC^{-1}
 \end{pmatrix}.
\tag{11}
\]

Its operator norm is bounded by that of the real symmetric matrix

\[
 \begin{pmatrix}3/2&\sqrt{468}\\\sqrt{468}&156\end{pmatrix}.
\]

Its larger eigenvalue and a strict rational comparison are

\[
 \frac{315+\sqrt{102969}}4<159,\qquad
 321^2-102969=72>0.
\tag{12}
\]

Equivalently, subtracting this two-by-two matrix from \(159\,1\) gives
positive first diagonal entry \(315/2\) and determinant \(9/2\).
Thus the complete matrix (11), including the mixed and contact blocks,
has norm at most 159.

Let \(F\) be any ordered \(2k\)-row matrix of test directions on the
**whole** joint \((\chi,\eta)\) space, with its ordinary lattice norm.
The associated degree-\(2k\) coefficient of the exponential in (5) is
the Pfaffian of (11) between those rows and their plain transposes.
Its exact exterior estimate is

\[
 \left|\text{degree-}2k\text{ coefficient in rows }F\right|
 \le159^k\sqrt{\det(FF^\dagger)}
 \le159^k\prod_{i=1}^{2k}\|F_i\|.
\tag{13}
\]

To verify the exterior factor, if the rows are independent, factor
\(F=RE\) with \(EE^\dagger=1\). Pfaffian congruence gives the factor
\(|\det R|=\sqrt{\det(FF^\dagger)}\), and the remaining skew matrix
has norm at most 159. Its determinant has absolute value at most
\(159^{2k}\), so its Pfaffian has absolute value at most \(159^k\).
Dependent rows give zero on both sides. No pairing-count factorial
occurs. Odd coefficients vanish before differentiation.

For completeness, give each of the complete finitely many tested source
directions \(F_i\) a nonnegative coefficient weight \(h_i\). The sum of
absolute coefficients with their product weights obeys

\[
 \sum_{\substack{I\subseteq\text{full direction list}\\|I|\ \mathrm{even}}}
      159^{|I|/2}\prod_{i\in I}h_i\|F_i\|
 \le\prod_i(1+\sqrt{159}\,h_i\|F_i\|).
\tag{14}
\]

After left differentiation in any ordered list of \(r\) distinct source
tags, its full remaining weighted coefficient sum is bounded by

\[
 159^{r/2}\prod_{i\text{ differentiated}}\|F_i\|\,
 \prod_{j\text{ remaining}}(1+\sqrt{159}\,h_j\|F_j\|).
\tag{15}
\]

This follows by applying (13) to each original coefficient of degree
\(r+|I|\); terms with the wrong parity are zero. Repeated differentiation
in the same Grassmann tag is zero. The estimate covers every source
grade and every ordered mixed source derivative. Physical smearing,
spacing and current normalization factors stay in the actual rows.

The bound in (13) is independent of the number of lattice sites for
fixed row norms. The product in (14) can grow with the number of sources.
No dimension-independent bound on that total coefficient sum is claimed.

For a fixed coarse gauge field whose physical fiber has positive gauge
mass, the cited orientation theorem gives
\(\operatorname{Pf}(CL_m)>0\). Divide (5), after the actual gauge fiber
integration, only by

\[
 3^{-6V_c}\int_{\mathrm{fiber}}
     \prod_pW_\beta(U_p)\operatorname{Pf}(CL_m(U))\,dU_{\mathrm{free}}>0 .
\tag{16}
\]

The result is a probability mixture of the complete exponential (5).
Equations (13)--(15) survive this mixture, with the supremum of the actual
row envelopes when they depend on the gauge field. Every generated
retained-field interaction remains in the mixture. General spectators
are obtained by differentiation and multiplication before integration.

Equation (16) is the lifted body's scalar coefficient. Integrating the
retained fields changes the denominator to the original physical
partition function. No bound on that change, on the final physical
signed ratio, or on arbitrary subsequent block depths follows here.

## 4. Full original collar and an explicit skew continuation

Let \(V\) range over all original real SU(2) link fields on the allowed
thermal tori with fundamental plaquette chord at most \(1/120\). This
closed collar contains the original admitted support. Its adjoint
plaquette chord is at most \(1/60\). Use the original independent
forward and backward adjoint matrix profiles, and set

\[
 N_\rho=\left\{x:\exists V,\ 
      \max_P\|1-V_P\|\le1/120,\
      \|x-\operatorname{profile}_V\|_\infty<\rho\right\},
 \qquad \rho=2^{-48}.
\tag{17}
\]

This real base has the full physical first-lift gap (7). No additional
small-plaquette guard is imposed. The \(Q\) here is the physical
increasing-coordinate root tree in (1), continued by its complete
polynomial path products. It is not the different center-anchored
normalized block in the donor transfer.

The original Wilson sign input on this whole collar obeys
\(\|H(V)\|\le7\) and \(H(V)^2\ge1/2\). All eight original hops give

\[
 \|H(x)-H(V)\|\le8\rho,\qquad
 \|H(x)^2-H(V)^2\|\le112\rho+64\rho^2\le120\rho .
\]

The original sign series uses
\(c_n=\binom{2n}{n}/4^n\), with \(0\le c_n\le1\), and is

\[
 \varepsilon_1(x)=\frac{H(x)}{16}\sum_{n\ge0}
       c_n(1-H(x)^2/256)^n .
\]

Its full slack satisfies

\[
 \|1-H(x)^2/256\|
 \le1-\frac1{512}+\frac{120}{256}\rho
 \le1-2^{-10}.
\tag{18}
\]

The series is therefore globally holomorphic on (17), using exactly
the original branch. Telescoping every noncommuting power, with
\(\sum_{n\ge0}(1-2^{-10})^n=2^{10}\) and
\(\sum_{n\ge1}n(1-2^{-10})^{n-1}=2^{20}\), gives

\[
\begin{aligned}
 \|\varepsilon_1(x)-\varepsilon_1(V)\|
 &\le\left[512+\frac7{16}\frac{15}{32}\,2^{20}\right]\rho\\
 &=215552\rho<2^{18}\rho,\\
 \|D_m(x)-D_m(V)\|&\le107776\rho<2^{17}\rho .
\end{aligned}
\tag{19}
\]

Independent complex ports need not preserve the Majorana relation
of the raw continued \(D_m(x)\). Specify the continuation of the actual
skew precision directly as

\[
 \frac{CD_m(x)+D_m(x)^TC}{2}+Q(x)^TC'Q(x).
\tag{20}
\]

Multiplication by \(C^{-1}\) defines the continuation of the existing
\(L_m\) in Sections 4 and 5. On every real profile this is exactly
\(D_m+Q^TQ\). Formula (20) is skew because \(C^T=-C\); it contains the
entire raw matrix and its transpose. Every fine and coarse coordinate
is unchanged. The continued \(Q^T\) is plain transpose, and charge
compatibility follows from its spin-independent paths. The continued
full source formula is obtained by completing this skew Gaussian.
No conjugate adjoint is used as a holomorphic operation.

Disjoint cells and the full eight-link paths give

\[
 \|Q(x)-Q(V)\|\le(1+\rho)^8-1\le255\rho<2^8\rho,\qquad
 \|Q(x)\|\le2 .
\tag{21}
\]

The Gram difference is at most
\((2+255\rho)255\rho<511\rho\), since \(\rho\le2^{-16}\).
Transpose and multiplication by the unit charge matrices preserve
operator norms. Equations (19)--(21) imply

\[
 \|L_m(x)-L_m(V)\|\le2^{18}\rho=2^{-30},\qquad
 \|G_m(x)\|\le312,\qquad
 \|G_m(x)-G_m(V)\|\le2^{34}\rho.
\tag{22}
\]

The inverse bound uses the Neumann expansion around (7); the difference
uses \(156\cdot312<2^{16}\). Decompose the full Schur-product difference
by changing its three factors in order. Equations (21)--(22) give

\[
 \|Q(x)G_m(x)Q(x)^T-Q(V)G_m(V)Q(V)^T\|
 \le2^{36}\rho.
\]

The coarse, mixed and fine contact blocks in (11) change by at most
\(2^{38}\rho\), \(2^{37}\rho\), and \(2^{34}\rho\), respectively.
Thus the complete joint matrix changes by at most

\[
 2^{40}\rho=2^{-8}<1.
\tag{23}
\]

Its norm throughout (17) is less than 160. Equation (13) on this tube
holds with \(160^k\) in place of \(159^k\).

For fixed test rows, evaluate the following derivatives at a real profile
\(\operatorname{profile}_V\) in the original collar. A gauge-profile
direction of norm at most one stays in (17) on a circle of radius
\(\rho/2\), so Cauchy's estimate gives

\[
 \left|\partial_t^n
   \left(\text{degree-}2k\text{ coefficient in rows }F\right)_{t=0}
 \right|
 \le n!\,2^{49n}\,160^k\sqrt{\det(FF^\dagger)}.
\tag{24}
\]

At the same real profile, for \(n\) specified unit directions, a polydisc
of radius \(\rho/(2n)\) gives
\((n\,2^{49})^n160^k\sqrt{\det(FF^\dagger)}\)
for their once-each mixed derivative. Repeated multiplicities use
their usual multi-index factorial. These statements concern the
polynomial after its lifted scalar Pfaffian is factored, at fixed
gauge field. No holomorphy of an arbitrary measurable spectator,
the smooth compact gauge collar, or the gauge-fiber mixture is asserted.

## 5. Full-collar Definition E pieces for the actual first lift

Definition E weights a connected support \(S\) by \(e^{a|S|}\);
each piece depends only on links with both endpoints in \(S\).
It bounds the complete matrix-entry row and column majorants.
All following supports are fine-lattice supports. A coarse endpoint
is the physical root \(3X\) in its complete 81-site cell.

### 5.1. The complete initial sign on the full collar

Start at \(a=2^{-5}\). The original R1 estimate, with all onsite and
eight-hop terms, gives

\[
 \|H\|_{a,\rho}
 \le6e^a+48(1+\rho)e^{2a}\le12+192=204<2^8.
\]

Here \(e^{2a}\le(1-2a)^{-1}<2\) and \(1+\rho\le2\).
Lemma A therefore gives

\[
 \|1-H^2/256\|_{a,\rho}
 \le2+204^2/256<2^9 .
\tag{25}
\]

Use (18) for its operator contraction and apply the original Lemma B with

\[
 a=2^{-5},\quad \kappa=2^9,\quad r=1-2^{-10},
 \quad w=2^{20},\quad L=2^{30},\quad d=2^{-216}.
\tag{26}
\]

Its intermediate radius and ball count satisfy

\[
 R=w(L-1)<2^{50},\quad |B|=(2R+1)^4\le2^{208},\quad
 d|B|\le2^{-8},\quad d\le a/2 .
\]

The complete far-support tail and the two power-\(w\) contributions obey

\[
\begin{aligned}
 \kappa e^{-a(L+1)}&\le2^{9-2^{25}}\le2^{-12},
 &u&\le1-2^{-11},\\
 12|B|e^{d|B|}u^w&\le2^{213-2^9}\le1/8,\\
 w\kappa^we^{-(a-d)(L+1)}
 &\le2^{20+9\,2^{20}-2^{24}}\le1/8 .
\end{aligned}
\tag{27}
\]

The original lemma consequently gives

\[
 q\le1/4,\quad Q\le2^{214},\quad
 \Sigma\le2+\frac43\left(\frac14+2^{234}\right)\le2^{236}.
\]

All sign powers remain. Their original coefficients satisfy \(c_n\le1\),
so the resulting full sign bound is

\[
 \boxed{\ \|\varepsilon_1\|_{2^{-216},\rho}\le
                  (204/16)\,2^{236}\le2^{240}\ } .
\tag{28}
\]

This is a direct full-collar calculation. It does not require the narrower
real base of the earlier all-level reference comparison.

### 5.2. The actual physical inverse and scalar logarithm

Set now \(a=2^{-216}\). The unchanged charge and chirality matrices
have row and column sums at most two within their four spinor
coordinates. These onsite multiplications do not enlarge any support.
Equation (28) therefore gives \(\|D_m\|_{a,\rho}\le2^{242}\).

Each complete \(Q\) cell piece has entries bounded by \(2/9\).
There are 972 fine coordinates and 12 coarse coordinates per cell.
Its row bound is 216 and its column bound is \(8/3\).
Since \(e^{81a}\le2\),

\[
 \|Q\|_{a,\rho},\ \|Q^T\|_{a,\rho}\le432<2^9.
\tag{29}
\]

Rectangular products obey the same Lemma A estimate: the intermediate
endpoint belongs to both supports, so their union is connected.
The transpose term in (20) costs at most four from the two charge
matrices. Consequently

\[
 \|L_m\|_{a,\rho}\le2^{245},\qquad
 \|1-L_m/2\|_{a,\rho}\le\kappa=2^{250}.
\tag{30}
\]

On a real profile, \(D_m^\dagger D_m\le\operatorname{Re}D_m\) and
\((Q^TQ)^2=Q^TQ\). The nonnegative square
\((D_m-Q^TQ)^\dagger(D_m-Q^TQ)\) yields

\[
 L_m^\dagger L_m\le2\operatorname{Re}L_m,\qquad
 \|1-L_m/2\|\le\sqrt{1-1/312}\le1-\frac1{624}.
\]

Since \(1/624>3\cdot2^{-11}\) and the perturbation from (22), divided
by two, is at most \(2^{-31}<2^{-11}\), the full complex tube has

\[
 \sup_{N_\rho}\|1-L_m/2\|\le r=1-2^{-10}<1 .
\tag{31}
\]

Apply the original Lemma B again, with

\[
 a=2^{-216},\quad \kappa=2^{250},\quad r=1-2^{-10},
 \quad w=2^{24},\quad L=2^{260},\quad d=2^{-1152}.
\tag{32}
\]

The \(L\) in (26) and (32) is the lemma's intermediate support
regrouping cutoff, not the physical \(L_m\). Both applications retain
their entire complementary tails. Here

\[
 R=w(L-1)<2^{284},\quad
 |B|=(2R+1)^4\le2^{1144},\quad
 d|B|\le2^{-8},\quad 0<d\le a/2.
\tag{33}
\]

Using \(e\ge2\), the remaining inequalities are

\[
 \kappa e^{-a(L+1)}
 \le2^{250-2^{44}}\le2^{-12},\qquad u\le1-2^{-11},
\]

\[
 12|B|e^{d|B|}u^w\le2^{1149-2^{13}}\le\frac18,\qquad
 w\kappa^w e^{-(a-d)(L+1)}
 \le2^{24+250\,2^{24}-2^{43}}\le\frac18 .
\tag{34}
\]

For the lemma's original \(q,Q,\Sigma\), this proves

\[
 q\le\frac14,\quad Q\le2^{1150},\quad
 \Sigma\le2+\frac43\left(\frac14+2^{1174}\right)\le2^{1176}.
\tag{35}
\]

Apply Lemma A to the full convergent series

\[
 G_m=\frac12\sum_{n\ge0}(1-L_m/2)^n,\qquad
 \log L_m=(\log2)1-\sum_{n\ge1}\frac{(1-L_m/2)^n}{n}.
\]

The resulting Definition E bounds are

\[
 \boxed{\ \|G_m\|_{d,\rho}\le2^{1175},\qquad
       \|\tfrac12\log L_m\|_{d,\rho}\le2^{1175}\ }.
\tag{36}
\]

For the logarithm, \(0<\log2<1\) and the \(n=0\) term of the sum
already contributes \(e^d\) to \(\Sigma\).

The branch is fixed without a vacuum assumption. Along
\(1+s(L_m-1)\), \(0\le s\le1\), the norm of one minus half this matrix
is less than one, and its product with \(C\) is skew and invertible.
Starting from \(\operatorname{Pf}(C)=1\), the Pfaffian derivative gives

\[
 \log\operatorname{Pf}(CL_m)=\tfrac12\operatorname{Tr}\log L_m .
\tag{37}
\]

Thus the exact logarithm of the scalar prefactor in (5) includes the
local constant \(-6V_c\log3\).

For the anchored sum of absolute scalar support coefficients, reduce
the rate to \(d/2=2^{-1153}\). The original function \(h\) in
shop_inputs.md obeys, for \(0<c\le1\),

\[
 h(c)\le384/(c-c^2/2)^4\le2^{13}c^{-4}.
\]

Using all 12 fine coordinates and (36), the support sum at an arbitrary
fixed fine site is at most

\[
 12h(d/2)\,2^{1175}
 \le2^{4+4625+1175}=2^{5804}.
\tag{38}
\]

The constant \(-6\log3\) per whole cell can be placed on that cell,
with its exact normalization retained. Including it gives the safe
anchored bound \(2^{5805}\).

### 5.3. All joint source blocks and their derivatives

The complete joint source matrix (11) has Definition E pieces as well.
Equations (29) and (36), with the literal factors \(3\) and \(\sqrt3\),
give the following block bounds at rate \(d\):

\[
\begin{aligned}
 \|3C'(1-QG_mQ^T)\|_{d,\rho}&\le2^{1197},\\
 \|\sqrt3\,G_mQ^T\|_{d,\rho}&\le2^{1185},\\
 \|G_mC^{-1}\|_{d,\rho}&\le2^{1176}.
\end{aligned}
\tag{39}
\]

The full joint row and column bound is at most \(2^{1198}\).
The joint space has at most 24 coordinates at a fine site carrying
a retained root, and 12 at the other fine sites. These are the
original fine source and coarse field coordinates. The regrouping
in (32) was performed on the full fine 12-coordinate \(L_m\); the
24-coordinate multiplicity is needed only for the final joint
anchored sum.

All pieces are covariant under physical real gauge transformations.
Complete paths have their endpoint transformation laws; the plain
transpose uses their real orthogonality. The two terms in (20), products,
whole-site row regrouping, and complete far tails preserve this covariance.

For a real link chart with the original derivative control \(Z\) through
order \(N\), Lemma C uses the exact multiplier

\[
 C'_N=N!(1+2^{N+48})^N(1+2^NZ^2)^N .
\tag{40}
\]

This \(C'_N\) is the existing scalar derivative constant of Lemma C and
is unrelated to the charge matrix \(C'\). It gives derivative-controlled
anchored scalar pieces bounded by \(C'_N2^{5805}\), and complete joint
quadratic pieces bounded by

\[
 C'_N\,2^{1198}\max(1,24h(2^{-1153}))
 \le C'_N\,2^{5828}
\tag{41}
\]

at rate \(2^{-1153}\). The complete exponential in (5), followed by the
actual gauge mixture, retains every resulting source and interaction
degree. Equations (36)--(41) bound its fixed-gauge logarithmic and
quadratic suppliers. They do not assert a local logarithm of the
gauge-integrated density.

## 6. Exact finite check, acceptance boundary and next estimate

The companion checker uses rational arithmetic in \(\mathbb Q(\sqrt3)\).
The command below was run and returned PASS: three complete Gaussian
fixtures, nine sign/normalization negative controls, the full 81-site
cell identities, and both exact regrouping budgets.
It checks all coefficients of a complete finite Gaussian fixture with
a singular original precision, the physical \(1/\sqrt3\) mean, kernel
precision three, and scalar \(3^{-6V_c}\). Six independent charge pairs
retain all twelve coordinates of each fixture site. The fixture
factorization proves equality of the full tensor product polynomial;
it does not stand in for a physical lattice gap proof. A separate exact
81-site transport calculation verifies (1) for the original root-tree
geometry and full spin/color multiplicity. Negative controls remove
the scalar or reverse contact/mixed signs. Integer checks verify the
displayed constant budgets. These finite checks do not prove the
analytic uniformity of Sections 3--5.

Run from the repository root:

~~~sh
python3 -I -B n1/research/overlap_adjoint_20261205/all_source_first_lift_envelope_check.py
~~~

The new result supplies the complete original-source first-lift envelope
and explicit support-cardinality bounds for its actual fixed-gauge
suppliers. Equations (13)--(16) hold on the full real admitted collar,
and the holomorphic operator and polymer bounds in (18)--(41) hold on
the independent-matrix tube (17) around that same full collar. The
Cauchy derivatives in (24), its mixed-derivative extension, and the
real-chart derivatives in (40)--(41) are centered on the real profiles;
no fixed Cauchy radius is asserted at the boundary of that tube.

The unchanged C14/C15 acceptance still requires the actual gauge-integrated
output, all physical source normalization factors, and the next input
domain on one physical trajectory with constants controlled at arbitrary
depth. Equation (16) does not control the terminal physical partition
function. No completion or grade change follows from this note alone.
The next missing estimate is a bound for the full gauge-fiber integration
in the source norm of the next physical block, including the scalar
normalization ratio and all generated higher source/retained-field
coefficients on that same trajectory.

