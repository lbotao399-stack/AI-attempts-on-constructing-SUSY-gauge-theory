# Localized determinant comparison for the actual first fermion shell

Independent derivation by `/root/shell_alternative`, OpenAI GPT-6 Astra Pro,
under Guo Shaoyang's P10 task. This is a bounded supplement for C16 / Issues
140 and 148, retaining the existing human owner Li Botao. Input repository
revision: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.

## 1. Fixed physical shell and assumptions

Use the actual Wilson--Majorana first ratio-three shell on a four-dimensional
thermal torus. All fine periods are divisible by three and exceed two; the
spatial directions are periodic and the original temporal antiperiodic seam
is retained. There are twelve spin/color coordinates per fine site.

The exact physical kernel has coefficient three and center `Q lambda/sqrt(3)`.
Its fine fluctuation matrix, scalar factor, and retained quadratic matrix are

\[
 M(U)=D_W(m;U)+Q(U)^TQ(U),\qquad
 f(U)=3^{-6V_c}\frac{\operatorname{Pf}(C_fM(U))}{\operatorname{Pf}(C_f)},
 \qquad D'(U)=3I-3Q(U)M(U)^{-1}Q(U)^T.
\]

Here Q is the original centered average over **all shortest paths**, with
endpoint normalization 1/9 on an 81-site cell. It is not replaced by a polar
block, a chosen path, or a coisometry. The input sources for the gap, complex
extension, and normalization are
`n1/research/october_route_20261125/w2_fermion_block/uniform_block/gap_decay_and_calendar.md`,
sections 2, 4, 5; the reality and orientation input is
`../body_soul/reality_and_complete_sources.md`, section 3.

For real compact U and real `m > -1/54`, the source proves

\[
 \operatorname{Re}M(U)\ge\gamma I,\qquad
 \gamma=m+1/54>0,\qquad \|M(U)^{-1}\|\le\gamma^{-1}.
\]

The oriented ratio in f is positive. This is positivity of the **lifted
first-shell factor**, not positivity of the original physical Pfaffian of
`C_f D_W` and not a positivity statement for an arbitrary generated interaction.

## 2. Rank paid by the changed links

Fix a background U and change a finite set S of fine unoriented links, retaining
the seam signs. Let `n_c(S)` count the centered cells containing at least one
changed **internal** link that can occur in a shortest path of Q. A link joining
different cells occurs in no Q path and contributes only to the Wilson hopping.

The change in the Wilson matrix on one link is a sum of its two directed
hopping blocks. Each spin projector has rank two and the full adjoint color
space has dimension three, so each directed block has rank at most six.
Therefore

\[
 \operatorname{rank}\Delta D_W\le12|S|.
\]

Only the Q rows for the affected cells change. Their full row dimension is
`12 n_c(S)`. Write `Q_new=Q+Delta Q`; the exact split

\[
 Q_{\rm new}^TQ_{\rm new}-Q^TQ
 =Q_{\rm new}^T\Delta Q+(\Delta Q)^TQ
\]

includes the quadratic change and bounds its rank by `24 n_c(S)`. Thus

\[
 r_S:=\min\{12V_f,\;12|S|+24n_c(S)\},\qquad
 \operatorname{rank}\Delta M\le r_S\le36|S|.
 \tag{R1}
\]

This argument is unaffected by arbitrary compact background curvature,
spinor mixing, temporal seam placement, or volume. It is a rank bound; it is
not a claim that the inverse or determinant response has finite spatial range.

## 3. Actual determinant comparison and higher jets

Complexify only these links in the source's `SO(3,C)` adjoint chart. Both
orientations must differ from their real-background values by at most epsilon
in Euclidean operator norm. Keep transpose, not conjugate transpose, in the
analytic `Q(z)^T Q(z)`. The source's path telescoping proves

\[
 \|\Delta M\|\le b(\epsilon)
 :=8\epsilon+(1+\epsilon)^8-1.
\]

Set `q=b(epsilon)/gamma` and require `q<1`. Define the Pfaffian logarithm by
continuation from the positive ratio at the fixed real background. The same
Neumann series that proves nonvanishing fixes this branch. Put
`A=M(U)^{-1} Delta M`; its rank is at most r_S and its norm at most q.
The exact trace series gives

\[
 \log\frac{f(z)}{f(0)}
 =\frac12\operatorname{Tr}\log(I+A)
 =\frac12\sum_{j\ge1}\frac{(-1)^{j+1}}j\operatorname{Tr}A^j.
\]

For a finite complex matrix of rank at most r_S, at most r_S eigenvalues are
nonzero, counted with algebraic multiplicity. Each eigenvalue has absolute
value at most the operator norm. Consequently
`|Tr A^j| <= r_S q^j`, including nonnormal A, and

\[
 \boxed{\left|\log\frac{f(z)}{f(0)}\right|
 \le\frac{r_S}{2}\big[-\log(1-q)\big].}
 \tag{R2}
\]

The physical factor `3^{-6V_c}` cancels only because this is a comparison of
the same shell, space, charge orientation, and normalization. For the effective
action `-log f`, the signed difference is the negative of the displayed
logarithm and has the same two-sided bound. (R2) replaces the extensive
`6 V_f` trace cost by an explicit local rank cost. It does not replace the
actual gauge-integrated shell estimate elsewhere in the packet.

For a single real gauge flow on S,
`U_e(t)=exp(t A_e) U_e(0)` with `A_e=i a_e.sigma`, `|a_e|<=1`, its analytic
adjoint transports obey `epsilon(R)<=exp(2R)-1` in the complex disk `|t|<=R`.
Thus the explicit sufficient condition and jet bound are

\[
 q(R)=\frac{8(e^{2R}-1)+e^{16R}-1}{\gamma}<1,
\qquad
 \left|\frac{d^n}{dt^n}\log f(U(t))\bigg|_{t=0}\right|
 \le \frac{n!}{R^n}\frac{r_S}{2}[-\log(1-q(R))],\quad n\ge1.
 \tag{R3}
\]

The background `log f(0)` is constant and drops out of all nonzero derivatives.
These are actual higher jets, proved from the explicit finite-path dependence
and a complex neighborhood; no low-order matching hypothesis is used.
For independent ordered gauge directions, use their ordered product chart.
On the polydisk `|t_j|<=R/n`, the total adjoint path displacement has the same
epsilon(R) bound. Cauchy then bounds the derivative with one mark in each of
n variables by `(n/R)^n` times the right-hand scalar bound of (R2). The order
of the product chart must be chosen to reproduce the declared ordered left
derivatives; the derivative marks have not been commuted.

A local coarse probe does not automatically yield this fine-link support S:
the actual lift and all its derivatives must be supplied before applying
(R2)--(R3) to such a probe. Likewise, these are ordinary finite-shell bounds,
not the lifted-tree summability estimate required by the full C16 iteration.

## 4. Exact actual Wilson-link fixture

Choose an allowed thermal torus, for example `12^4 -> 4^4`, and one centered
3^4 cell away from the temporal seam. All spatial fundamental links initially
equal I. All temporal links equal I except the temporal seam, where they equal
`i sigma_3`. The seam-decorated adjoint transport is
`(-1) Ad(i sigma_3)=diag(1,1,-1)`, so the first two color directions admit
thermal parallel sections and the third retains the antiperiodic sign. No
boundary condition, holonomy integral, or physical coordinate is removed.

Change the single spatial link from the cell root 0 to `e_1` from I to
`i sigma_3`. Its adjoint acts by -1 on the first two colors and +1 on the third.
For an endpoint `r in {-1,0,1}^4` with `r_1=1`, a shortest path from the root
uses this particular root edge precisely when direction 1 is taken first.
Among the `k!` equally weighted orders, where `k=# {mu:r_mu !=0}`, this has
probability `1/k`. If `r_1 !=1`, the probability is zero. Thus on either charged
color the original and changed Q rows are exactly

\[
 q_r=1/9,\qquad
 q'_r=1/9-\frac{2\,1_{r_1=1}}{9k}.
 \tag{R4}
\]

The unchanged third color and every other cell contribute zero to `Delta M`.
An exact spin change of basis diagonalizing the one involved gamma matrix
has eigenvalues +1 and -1, each with multiplicity two. It changes no matrix
rank and does not discard any spinor. On each charged spin eigencomponent,
the complete change of M is the 81 by 81 rational matrix

\[
 q'q'^T-qq^T+2E_{0,e_1}
 \quad\hbox{or}\quad
 q'q'^T-qq^T+2E_{e_1,0},
 \tag{R5}
\]

according to the hopping orientation. The Wilson coefficient is exactly two:
the relevant projector acts as one and the changed adjoint link is -1 instead
of +1. The block penalty has coefficient one, as required by the physical
coefficient-three retained kernel.

Exact rational elimination gives

\[
 \|q\|^2=1,\quad \|q'\|^2=175/243,\quad q^Tq'=61/81,
\]

\[
 \operatorname{rank}(q'q'^T-qq^T)=2,
 \qquad \operatorname{rank}\text{each matrix in (R5)}=3.
\]

There are two charged colors times four spin coordinates, hence the complete
matrix difference has rank 24. All remaining coordinates, including the
third color, are explicitly unchanged. This is a 972-coordinate local block
inside the full lattice matrix, not a replacement model or a claimed scalar
determinant value. Dropping the Q variation would instead give rank eight,
which is the included negative control.

The finite change `I -> i sigma_3` is used to test exact rank and all-path
coefficients. It is **not** asserted to meet the small-q condition in (R2),
and no numerical determinant comparison is inferred at that endpoint.

## 5. Verification receipt

The full rational computation was executed with the standard-library Python
interpreter through the authorized RDC device MacBook-Pro-3.local, first
by the supplement author and again by the primary agent. Reproduce from
the repository root:

    python3 -I -B n1/research/cliff40_20261126/06/verify_shaoyang_p10_rank.py

The actual final receipt is shaoyang_p10_validation.json. The program
computes both matrix ranks by exact Fraction elimination and checks the
omission negative control. The analytic
rank and trace-series proofs above, not this single fixture, establish
(R1)--(R3). No GPU, repository mutation, score change, or claim of full
milestone acceptance was made by this sub-agent.
