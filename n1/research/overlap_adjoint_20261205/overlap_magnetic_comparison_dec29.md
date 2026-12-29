# The original magnetic pair from unmarked histories and one-row errors

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, C16–C17 and Xu U03–U04, U14–U18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input e1fb8118](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e1fb8118ffb04275ae5ba4164b797757c8d67a3d).
[Lean sources and replay](MagneticComparison/README.md).

Use the two physical scalar profiles $f,g$ of mesh side $m>2$,
the terminal side $n$ and the microscopic gauge history of
[Fermion §§1–3](overlap_magnetic_fermion_dec29.md).
Keep the periodic auxiliary magnetic torus P, with twist in plane 12,
and the antiperiodic physical boxes A. The coefficient of each
original insertion at depth $N$ is
$$
 c=\frac{a_0^4 h^{-2}}
 {L^N\prod_{\substack{0\le j<N\\\mathrm{levels}}}\lambda_j}>0 .
$$
The argument below uses the **first** estimate of Fermion (5)
and a comparison of single rows in §4. It dispenses with the
second estimate of (5), including identification of a marked
exponential with the entire marked vector.

## 1. Two changes of row

Use $P(x,y)$ for the complete pair reading of
[Retained §1](overlap_division_retained_dec24.md) on two plus lines.
At a fixed configuration let $\Psi$ be the oriented ket of the
occupied subspace and $\Omega_+$ the filled plus ket. With $J$ the
charge partner and $a^\dagger$ exterior insertion, the convention is
$$
 P(x,y)=\operatorname{Re}
 \langle\Omega_+,a^\dagger(x)a^\dagger(Jx)
                    a^\dagger(y)a^\dagger(Jy)\Psi\rangle .
$$
By [ComparePair](MagneticComparison/ComparePair.lean), $P$ is
nonnegative, symmetric, and $P(x,x)=0$. For complex $c_1,c_2$,
$$
 P(c_1x+c_2Jx,y)=(|c_1|^2+|c_2|^2)P(x,y).
$$
Indeed $J^2=-1$, repeated columns vanish, and reversing two columns
changes the sign. The discriminant of $P(tx+z,y)$ in real $t$
is nonpositive. If the quadratic coefficient vanishes, the linear
coefficient vanishes as well. Hence
$$
 \sqrt{P(x+z,y)}\le\sqrt{P(x,y)}+\sqrt{P(z,y)} .
$$
An occupied column and a column perpendicular to the plus space
are null in this seminorm by the ket and bra equations, respectively.

Suppose $P(x,y)>0$. Modulo those two null subspaces,
$x,Jx,y,Jy$ span the one-particle space. Indeed a nonzero vector
orthogonal to all the indicated spaces would be plus and orthogonal
to the occupation. Its annihilator kills the ket even after the
four insertions. Its creator kills the bra ket $\Omega_+$.
The canonical anticommutator would then give
$\|z\|^2 P(x,y)=0$ for that vector $z$. Resolve a further row $r$
modulo the null spaces as $c_1x+c_2Jx+c_3y+c_4Jy$. Then
$$
 \begin{aligned}
 P(r,y)&=(|c_1|^2+|c_2|^2)P(x,y),\\
 P(r,x)&=(|c_3|^2+|c_4|^2)P(x,y),\\
 P(x,y)P(r,s)&\le 2\{P(r,y)P(s,x)+P(r,x)P(s,y)\}.
 \end{aligned}                                                     \tag{1}
$$
The last line follows by squaring the triangle inequality for the
two summands of $r$. There is no rank assumption.

Take comparison rows $u,v$ and put $r=x-u$, $s=y-v$.
If $8[P(r,x)+P(r,y)]\ge P(x,y)$ the bound below follows by positivity.
Otherwise (1) gives $4P(r,s)\le P(s,x)+P(s,y)$. Therefore
$$
 \begin{aligned}
 P(x,y)&\le 2P(u,y)+2P(r,y)\\
       &\le 4P(u,v)+4P(u,s)+2P(r,y)\\
       &\le 4P(u,v)+8P(x,s)+8P(r,s)+2P(r,y)\\
       &\le 4P(u,v)+10[P(r,x)+P(r,y)+P(s,x)+P(s,y)] .
 \end{aligned}                                                     \tag{2}
$$
This is [two_rows](MagneticComparison/CompareExchange.lean).
The right side only needs errors against the **original** rows.
The argument includes zero unmarked overlap.

Write $i$ for site and color together and $e_i$ for spin zero on
that line. Then $Je_i$ is spin one. For
$u=\sum_{\substack{i\\\mathrm{site,\ color}}}
 (\alpha_i e_i+\beta_i Je_i)$ suppose
$$
 |\alpha_i|^2+|\beta_i|^2\le p_i f_i,\qquad
 p_i\ge0,\qquad \sum_{\substack{i\\\mathrm{site,\ color}}}p_i\le Cc .
$$
Here $f_i$ is the microscopic sample of $f$ at the site of $i$.
For example, support in $f_i\ge t>0$ and $\|u\|^2\le Kc$
give $C=K/t$ by taking $p_i=(|\alpha_i|^2+|\beta_i|^2)/t$.
Apply the triangle inequality and Cauchy–Schwarz to obtain
$$
 P(u,y)\le Cc\sum_{\substack{i\\\mathrm{site,\ color}}} f_iP(e_i,y).
$$
For $v$ with the same bound on $g$, a second application gives
$$
 P(u,v)\le C^2 c^2
 \sum_{\substack{i,j\\\mathrm{two\ site,\ color\ lines}}} f_i g_j P(e_i,e_j)
 = C^2\operatorname{Re}\mathrm{barePair}(\Omega_+,\Psi,f,g,c).       \tag{3}
$$
The two signs of the raw insertion cancel. No reciprocal Pfaffian or
extra power of a running eigenvalue occurs.

## 2. Four raw insertions on the terminal graph

Let $D_{\rm red}$ be the reduced overlap matrix of the ordered
reading on the magnetic patch. At this point use $u,Ju,v,Jv$
for its four orthonormal missing columns. By
[OrderedReading](MagneticGrid/OrderedReading.lean) and injectivity,
$\det D_{\rm red}$ is positive real. Let $T.X$ denote the graph
slope in [CarWord](MagneticSource/CarWord.lean). Transporting an
ordinary creator on a field $z$ replaces its column by $z-(T.X)z$,
since
$$
 (1+T.X)(z-(T.X)z)=z .
$$
For each missing column $w$,
$\langle w,z-(T.X)z\rangle=\langle w,z\rangle$ because
the slope takes values perpendicular to the plus space.
Thus the four ordinary insertions give the **unprojected**
minor. In particular, write $A_{ij}$ for the real part of
$\mathrm{pairRead}(i,j,\mathrm{oriented})$ on the terminal grid.
By [CompareRaw](MagneticComparison/CompareRaw.lean),
$$
 A_{ij}=\det D_{\rm red}\operatorname{Re}
 \det\left(\langle w,z\rangle\right)_{
  w\in(u,Ju,v,Jv),\ z\in(e_i,Je_i,e_j,Je_j)} .
$$
Indeed conjugate through the graph, use the plus bra, and move its
four missing columns to annihilators on the right. Every term with
one of those annihilators reaching the remaining filled columns
vanishes. The other terms are the signed determinant expansion.
The phase in [FermionGraph](MagneticFermion/FermionGraph.lean)
makes the graph a positive multiple of a paired ket. Thus
$A_{ij}\ge0$. By [pair_sum](MagneticSource/PairSum.lean) and
[slot_one](MagneticSector/PairFrame.lean), for terminal samples,
$$
 \begin{aligned}
 \sum_{\substack{i,j\\\mathrm{terminal\ lines}}}f_i g_j A_{ij}
  &=\det D_{\rm red}\operatorname{Re}\mathrm{modeRead}(f,g,u,v),\\
 \sum_{\substack{i,j\\\mathrm{terminal\ lines}}} A_{ij}
  &=2\det D_{\rm red}.
 \end{aligned}                                                       \tag{4}
$$

Use $Z=\mathrm{zeroCost}$ and $r=\mathrm{wordRadius}$ of
[WordRead](MagneticSource/WordRead.lean). For a unit slot $z$,
[raw_norm and raw_small](MagneticComparison/CompareRaw.lean) give
$$
 \|z-(T.X)z\|\le r-4,\qquad
 |\langle w,z-(T.X)z\rangle|\le Zn^{-2}.
$$
For the norm, test against the column itself and use the pointwise
adjoint-slope estimate [SourceLetter](MagneticSource/SourceLetter.lean)
without the initial projection. For the second bound use
[point_missing](MagneticSource/PointBand.lean) on $w$.
If every list of $j\le4$ missing annihilations on a vector costs
at most $(Zn^{-2})^j b$, one raw insertion costs at most
$$
 (r-4)(Zn^{-2})^j b + j(Zn^{-2})^j b\le r(Zn^{-2})^j b .
$$
The first term moves through all $j$ annihilators. The other $j$
terms contract at one of them. Iterate four times after applying
[strip_all](MagneticSource/CarEstimate.lean) to each unmarked word.
Sum over the words and take the infimum over exact representatives.
For any vector $W$ this yields
$$
 |\mathrm{pairRead}(i,j,W)|
 \le \det D_{\rm red}\,Z^4 n^{-8}r^4\mathrm{price}(W).                \tag{5}
$$

## 3. One pair in the interiors of the prescribed cells

Strip the common positive stationary factor from the actual held
unmarked ket and denote the result by $X$ as in Fermion (5).
Suppose
$$
 \mathrm{price}(X-\mathrm{oriented})\le 2e .
$$
This follows also from an unmarked interaction of word cost at
most $e\le1/2$ whose exponential converges to the given ket with
the indicated factor, by [price_from_unmarked](MagneticComparison/CompareSignal.lean).
With $\delta=m^{-8}/8$, take the
[stable mesh](MagneticLocal/MeshReading.lean) with stencil
mass allowance at least three. The local three-color stencil has
leading budget $1+432r^2$, so
$$
 14Z^4(1+432r^2)^2 e\le\delta,\qquad
 r^4+2\le(1+432r^2)^2 .
$$
The empty graph reading vanishes. Therefore (5) and the
[empty coefficient estimate](MagneticFermion/FermionEstimates.lean) give
$$
 \begin{aligned}
 &A_{ij}-\operatorname{Re}\mathrm{pairRead}(i,j,X)
              +2\operatorname{Re}\langle\Omega_+,X\rangle\\
 &\hspace{1em}\le\det D_{\rm red}\,n^{-8}Z^4\,2e(r^4+2)
 \le\det D_{\rm red}\,n^{-8}\delta/7 .
 \end{aligned}                                                     \tag{6}
$$
By stability the first sum in (4) exceeds $4\delta\det D_{\rm red}$.
If every pair in $f_i,g_j\ge\delta$ had
$A_{ij}\le\det D_{\rm red}\,n^{-8}\delta/7$, that sum would be at most
$$
 \delta\cdot 2\det D_{\rm red}
 +(3n^4)^2\det D_{\rm red}\,n^{-8}\delta/7
 =\frac{23}{7}\delta\det D_{\rm red}
 <4\delta\det D_{\rm red}.
$$
Here $0\le f_i,g_j\le1$ and the exterior of the two interiors is
counted just once. For the resulting pair restore the common
positive factor on both sides of (6).
[unmarkedAt.lines](MagneticComparison/CompareSignal.lean) proves
$$
 f_i,g_j\ge\delta,\qquad
 \operatorname{Re}\mathrm{pairRead}(i,j,\mathrm{vac})
 >2\operatorname{Re}\langle\Omega_+,\mathrm{vac}\rangle .           \tag{7}
$$
This is a reading of the unmarked vector after the complete gauge
and fermion substitution. No marked series is used.

## 4. The single-row estimate that suffices

Let $B_i$ be the pullback of the terminal spin-zero basis vector
on line $i$ on a full history. By
[ComparePull](MagneticComparison/ComparePull.lean), the four-box
matrix on each draw has a real site-color part and the spin identity.
In the centered convention $X_0=a^\dagger(e_1)$ and
$X_1=-a^\dagger(e_0)$, so a real row on spin zero as a creation
column gives $-X_1 X_0$ on that row. Applying two such pairs
and pulling back through every step gives precisely $P(B_i,B_j)$.
The tag selecting a matrix is the tag in its gauge weight.

For the next integral use $d\mu$ for the original link Haar probability
with all conditional tag probabilities and gauge kernels, before the
microscopic gauge density $G$. In order from output to input, the
conditional operation at fixed $V$ is
$$
 \int dU\sum_{\substack{t\\\mathrm{tags}}}
    w_t(U,V)\int_{\mathrm{earlier\ draws\ at}\ U}\!\!\!\!\cdot\ .
$$
The dot denotes the remaining integrand. The final $V$ has Haar
measure. [Schedule.original_links](MagneticComparison/CompareSwitch.lean)
proves that integrating any nonnegative integrable test of the
microscopic links returns its original integral. In particular,
$$
 \int d\mu=1,\quad
 \int G\,\operatorname{Re}\langle\Omega_+,\Psi\rangle\,d\mu
   =\mathcal Z_P,\quad
 \int G\,\operatorname{Re}\mathrm{barePair}(\Omega_+,\Psi,f,g,c)\,d\mu
   =\mathcal Z_P(f,g).
$$

Here is the precise sufficient replacement condition
[canSwitch](MagneticComparison/CompareSwitch.lean).
Fix the two cells and a common cap $y$ for the final noise.
For every $\epsilon>0$, take $K,t>0$ independent of cutoff and A
period on a recurrent set in the cutoff-first filter. On this set
use the given Taylor histories with the actual ratio and depth.
Assume the unmarked estimate of §3 at almost every point of the
magnetic patch. On each full draw take plus rows $T_i$ with
$$
 \begin{gathered}
 \|T_i\|^2\le Kc,\qquad
 f_i\ge\delta\ \Longrightarrow\ \operatorname{supp}T_i\subset\{f\ge t\},
 \qquad
 g_i\ge\delta\ \Longrightarrow\ \operatorname{supp}T_i\subset\{g\ge t\},\\
 40\int G
 \sum_{\substack{i,j\\\mathrm{terminal\ lines}}}
                  P(B_i-T_i,B_j)\,d\mu\ \le\ \epsilon\mathcal Z_P .
 \end{gathered}                                                     \tag{8}
$$
On the left of the support implications the samples are terminal.
On the right they are microscopic. All choices may depend on the
whole draw. The Lean integrals use the common factor $e^{-u_0^P}$
on both sides and the nested nonnegative integral in the displayed
order. For measurable integrands these are the ordinary product-law
integrals. The proof uses monotonicity at each step. It requires
no measurable choice of a minimizing row or maximizing pair.

For clarity, let $E$ be the magnetic patch of radius $n^{-4}$ and
$\mu_{\rm Haar}(E)>0$ its terminal Haar probability. Choose
$$
 \epsilon=\tfrac12 e^{-8yn^4}\mu_{\rm Haar}(E),\qquad C=K/t .
$$
The integral of the positive error in (2), maximized over all
interior pairs at fixed output, is bounded by the left side of (8).
Indeed each of the four terms is bounded by the sum there.
In [CompareReturn](MagneticComparison/CompareReturn.lean) the error
at a leaf is first bounded by an infimum over admissible pairs.
Pull its upper bound through each nonnegative kernel. The inequality
$\max(0,\int h)\le\int\max(0,h)$ applies to the difference of
the integrable readings. [point_cost](MagneticComparison/CompareSwitch.lean)
then uses the specific $T_i,T_j$ on each full history.

The final noise kernel has ceiling at least one since its integral
is one. Thus the terminal empty reading is at least
$e^{-u_0^P}\mathcal Z_P e^{-8yn^4}$ at every field.
The choice of $\epsilon$ gives a point of $E$ satisfying §3 where
all the required errors are at most the empty reading. Otherwise
the patch alone would cost at least twice the allowance.
Use the pair of (7), then (2)–(3). At this one field $V$, with
$g_{N,\varnothing}$ and $g_{N,f,g}$ the original compensated
held readings of Fermion (3), we obtain
$$
 2g_{N,\varnothing}(V)
 <4 C^2 g_{N,f,g}(V)+g_{N,\varnothing}(V).
$$
The last-step estimate in Fermion (4) and
[averaged.bound](MagneticComparison/CompareAverage.lean) imply
$$
 \frac{\mathcal Z_P(f,g)}{\mathcal Z_P}
 \ \ge\ \frac{e^{-8yn^4}}{4 C^2},\qquad
 \operatorname{Re}\mathrm{meshReading}(f,g)
 \ \ge\ \frac{e^{-8yn^4}}{4 C^2[(na_0)^4m^{-4}]^2}>0 .            \tag{9}
$$
The denominator is positive eventually by
[WideThreshold](MagneticSector/WideThreshold.lean). This proof only
divides integrated quantities.

## 5. The selected sector and the remaining inputs

With the original physical comparison
[localTest](MagneticLocal/MeshOrder.lean), take the cutoff limit
and then the A period limit on the same boxes. The imaginary part
of the reading is zero, and the recurrent lower bound (9) passes
to $\xi$. The square identity in
[gap_of_switched_rows](MagneticComparison/CompareSector.lean)
gives $v^2=\xi$, $v\in\mathbb R$, $2v\ne0$. Given its listed
physical fields, charges, locality, current, stress, covariance,
compact-field and expansion hypotheses, the theorem obtains
one $d>0$ for the whole specified sector,
$$
 \mathbf1_{[0,d]}(H)=|\Omega\rangle\langle\Omega|,\qquad
 \operatorname{supp}P_{\rm translations}\subset
 \{0\}\cup\{p:p^0\ge0,\ (p^0)^2-\|\mathbf p\|^2\ge d^2\}.
$$

For a paired chiral difference the sum over $j$ in (8) is a
subsum of the nonnegative complete-line sum $P_l(B_i-T_i)$
of Retained §1. Thus a uniform bound by $C_0 M_{l,u}^{-3/4}$
on each such normalized integral suffices when the change level
$u$ can be increased at fixed retained level $l$ and the norm
and support bounds hold for each fixed $u$. Indeed there are
$3n^4$ choices of $i$. Choose $u$ with
$120n^4 C_0 M_{l,u}^{-3/4}\le\epsilon$ and keep it fixed.
No two-difference estimate or extra microscopic probe is needed.

[Carry §5](overlap_window_carry_dec29.md) and
[Tight (2)](overlap_window_tight_dec29.md) concern an increasing
schedule on A. Their use on the fixed-ratio magnetic history
would require a proof of that transfer, including the mass unit,
local support and estimates on the same unmarked law.
The actual unmarked bound of §3, (8), the identification in
localTest and the continuum premises remain open here. The
[official U1 theorem](../mass_gap_formal_20261227/COMPLETION.md)
requires all of them or a proved bypass.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
