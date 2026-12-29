# Four separated insertions on the same magnetic history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C17 and Xu U03–U04, U14–U18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input 94d69593](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/94d69593422238b784a8203087e6c1f363996e33).
[Lean and replay](MagneticSeparated/README.md).

Use the periodic magnetic torus P with seam in plane 12, the physical
antiperiodic boxes A, the original pair of mesh profiles $f,g$ of
side $m>2$, and the terminal side $n$ of
[Comparison §§1–3](overlap_magnetic_comparison_dec29.md).
We separate both members of each charge pair. The price is one
length moment above the growth exponent in §4 and convergence of
four individual columns at a fixed intermediate scale. The moment
and convergence are hypotheses.

## 1. Positivity with independent columns

Write $J$ for the charge partner. With plus bra $\Omega_+$, occupied
ket $\Psi$ and exterior insertion $a^\dagger$, the ordered reading is
$$
 \mathrm{splitRead}(x,y,z,w)=
 \langle\Omega_+,a^\dagger(x)a^\dagger(Jy)
 a^\dagger(z)a^\dagger(Jw)\Psi\rangle .
$$
Its diagonal equals $P(x,z)\ge0$ of Comparison (1). Hold the last
pair equal. The resulting form in $x,y$ is linear in the first
argument and antilinear in the second. Positivity on the diagonal
makes it Hermitian. Subtract a phase times $y$ from $x$ so the
two mixed terms together are twice the modulus. Hence
$$
 |\mathrm{splitRead}(x,y,z,z)|\le [P(x,z)+P(y,z)]/2 .
$$
Commuting the pairs contributes four transpositions. Thus for fixed
$z,w$ the absolute diagonal in the first pair is bounded by
$G(x)=[P(x,z)+P(x,w)]/2$. For the complex diagonal
$D(x)=\mathrm{splitRead}(x,x,z,w)$ use
$$
\begin{aligned}
 4\,\mathrm{splitRead}(x,y,z,w)
 &=D(x+y)-D(x-y)+i[D(x+iy)-D(x-iy)],\\
 G(x+y)+G(x-y)&=2[G(x)+G(y)],\qquad G(iy)=G(y).
\end{aligned}
$$
For the original mass coefficient $c$ and the localization costs
$Cc,Cc,Dc,Dc$ in $f,f,g,g$ from Comparison (3),
[the two polarizations](MagneticSeparated/ApartPrice.lean) give
$$
\begin{aligned}
 |\mathrm{splitRead}(x,y,z,w)|
 &\le \tfrac12 [P(x,z)+P(x,w)+P(y,z)+P(y,w)]\\
 &\le 2CD\operatorname{Re}\mathrm{barePair}(\Omega_+,\Psi,f,g,c).
\end{aligned}                                                        \tag{1}
$$
In particular this holds on each microscopic draw, including zero
unmarked overlap.

## 2. Four distinct terminal sites from the unmarked estimate

Let $A_{ij}$ be the nonnegative diagonal graph reading on terminal
site-color lines $i,j$, with $M=\det D_{\rm red}>0$ as in
Comparison (4). For $\delta=m^{-8}/8$, the stable mesh gives
$$
 \sum_{\substack{i,j\\\mathrm{terminal\ lines}}} A_{ij}=2M,\qquad
 \sum_{\substack{i,j\\\mathrm{terminal\ lines}}} f_i g_j A_{ij}>4M\delta .
$$
Use $Z=\mathrm{zeroCost}$ and $r=\mathrm{wordRadius}\ge1$ of
Comparison (5), and $C$ here for the mesh remainder cap. Let $X$
be the held unmarked ket after dividing out its common positive
exponential. Assume at one terminal field in the patch
$$
 \mathrm{price}(X-\mathrm{oriented})\le 2e,\qquad
 14Z^4(1+432r^2)^2\le C,\qquad Ce\le\delta .
$$
Transport of the four creators through the same graph replaces each
column $z$ by $z-(T.X)z$, where $T.X$ is the graph slope.
Each missing column annihilates the correction by orthogonality.
The argument of Comparison (5) applies with four independent columns.
For the empty word and then the perturbation it gives
$$
\begin{aligned}
 A_{ij}&\le M n^{-8}C,\\
 |\mathrm{twinRead}(\mathrm{oriented})|-|\mathrm{twinRead}(X)|
 +2\operatorname{Re}\langle\Omega_+,X\rangle
 &\le M n^{-8}Z^4\,2e(r^4+2)\le M n^{-8}\delta/42 .
\end{aligned}                                                        \tag{2}
$$
Here `twinRead` takes the four spin-zero point columns in (1).
The last estimate uses $6(r^4+2)\le(1+432r^2)^2$.
See [the four word estimates](MagneticSeparated/ApartWords.lean).

Use the lifted maximum distance on the unit torus. Assume that
$f_i,g_j\ge\delta$ puts the two sites farther than $d/n$ apart.
This follows from separation of the two supports modulo periods
and the buffer in [Localization §1](overlap_magnetic_localization_dec29.md).
Also require
$$
 216(2d+1)^4 C\le n^4\delta .
$$
To choose a seventh pair after at most six choices, exclude the
$d/n$ neighborhoods of previously chosen first sites on the first
side, and of second sites on the second side. Each exclusion covers
at most $18(2d+1)^4$ lines, counting all three colors and allowing
repeated torus images. By (2) each costs at most
$18(2d+1)^4\,3n^4 M n^{-8} C\le M\delta/4$.
Outside the two interiors the weight $f_i g_j$ is at most $\delta$.
If all remaining interior entries were at most
$t=M n^{-8}\delta/7$, the weighted sum would be at most
$$
 2M\delta+2M\delta/4+9n^8t=\tfrac{53}{14}M\delta<4M\delta .
$$
[Seven choices](MagneticSeparated/ApartSeven.lean) therefore give
$(i_k,j_k)$ with all fourteen sites mutually farther than $d/n$
and $A_{i_kj_k}>t$.

Use the ordinary point columns $e_i$ in spin zero. Form the
seven-by-seven matrix of graph readings on
$(e_{i_k},Je_{i_l},e_{j_k},Je_{j_l})$ in creator order.
It is $M$ times the determinant against the four missing columns
$u,Ju,v,Jv$. Expansion in columns one and three gives six products
of two-row minors, one factor depending on $k$ and the other on
$l$. Thus its rank is at most six. If all off-diagonal moduli
were at most $t/6$, strict row diagonal dominance would give
rank seven. Use [the resulting off-diagonal](MagneticSeparated/ApartFactor.lean)
in (2). Restoring the common exponential yields
$$
 |\mathrm{twinRead}(i_k,i_l,j_k,j_l,\mathrm{vac})|
 >2\operatorname{Re}\langle\Omega_+,\mathrm{vac}\rangle .           \tag{3}
$$
[The mesh proof](MagneticSeparated/ApartChart.lean) also gives both
buffers eventually for $d\le A(1+\mathrm{blockRadius}(x))$ at
$n\ge\mathrm{targetSide}(x)$ with fixed $A,m$ and cap data.

## 3. Recovering the complex integral at a held terminal field

Fix that field $V$. In [Localization §3](overlap_magnetic_localization_dec29.md)
keep the past reference measure times its density at $V$, denoted
here by $\mu_V$. Its total mass is the original gauge chain applied
to $1$ at $V$. No division by this mass is made. For the original
four transferred columns $B$, write $F$ for the complex microscopic reading
of §1, including the compensated microscopic gauge density. Write
$x$ for the left side of (3) before taking the modulus.

For $c_1\in\mathbb C$ and $b\in\mathbb R$ the measured exterior
step pulls the four point rows back in order. At each step the
real linear functional $\operatorname{Re}(c_1\,\mathrm{splitRead})$
commutes with the finite Bochner integral. Add $b$ times the
unmarked gauge chain on $1$ before taking the positive part.
The positive part of an integral is bounded by the integral of
the positive part. [Iterating](MagneticSeparated/ApartPull.lean)
and [identifying the measure](MagneticSeparated/ApartKernel.lean) gives
$$
 [\operatorname{Re}(c_1 x)+b\mu_V(1)]_+
 \le\int [\operatorname{Re}(c_1 F)+b]_+\,d\mu_V .
$$
The finite-cutoff bound on the gauge factor times the product
of the four column bounds makes $F$ bounded and integrable by
[the entrywise proof](MagneticSeparated/ApartDensity.lean).
Choose $b$ at least the bound times $|c_1|$. Cancel the resulting
$b\mu_V(1)$ and use both signs of the real and imaginary tests.
With `signedHeld` the integral of the ordered microscopic reading,
[the exact identity](MagneticSeparated/ApartHeld.lean) is
$$
 x=\int F\,d\mu_V=\mathrm{signedHeld}(B).
                                                                    \tag{4}
$$

## 4. Cost of connecting two columns

Number levels $k$ from the terminal side, with ratio $L>1$ and
depth $N$. For added reach at most $W(N-i)/n_{i+1}$ in integration
order as in Localization (2), every final segment of the matrix
product has reach at most $(2+3W)/n$. Suppose
$d\ge 2(2+3W)+1$. A chain of total length $s$ in site units at
side $L^k n$ joining nonzero entries descending from distinct
members of the four must satisfy
$$
 d/n<2(2+3W)/n+s/(L^k n),\qquad s>L^k.
$$
[The support proof](MagneticSeparated/ApartReach.lean) adds the
integer translates at each link, including across seams.

Write $Z$ now for the nonnegative held empty reading on the
right of (3) without the factor two. At a fixed intermediate
level $u\le N$ use the following hypotheses for **each** assignment,
original $B$ and corrected $T$, on this same history.

* There are readings $I_k$, $u\le k\le N$, ending at (4) or its
  corrected integral. For $u\le k<N$ their difference
  $I_{k+1}-I_k$ is a convergent sum of complex contributions
  $v_s$ over integer lengths $s$. Each nonzero term admits a
  joining chain as above. For some integer $P\ge0$ and every
  finite set of lengths $F$ require
  $$
    \sum_{\substack{s\in F\\\mathrm{chain\ lengths}}}
       s^{P+1}|v_s|\le ZM (L^k)^P .
  $$
  Here $M\ge0$ is uniform in $u,k,N$ and the A periods.
* At $u$ both readings are evaluations of the same four-additive
  map on their respective four single coefficients. On arguments
  $x_1,\ldots,x_4$ its modulus is at most
  $ZC\|x_1\|\|x_2\|\|x_3\|\|x_4\|$. At this fixed $u$, take $C>0$
  bounding all eight norms, and $\epsilon$ bounding the four
  norms of corresponding differences.

By [the length estimate](MagneticSeparated/ApartLength.lean),
$(L^k)^{P+1}\sum_{\substack{s\in F\\\mathrm{chain\ lengths}}}|v_s|
 \le ZM(L^k)^P$. Pass to the sum, telescope in $k$, then replace
the four arguments at $u$ one at a time. [This gives](MagneticSeparated/ApartCut.lean)
$$
 |\mathrm{signedHeld}(B)-\mathrm{signedHeld}(T)|
 \le Z\left(\frac{2M L^{-u}}{1-L^{-1}}+4C^4\epsilon\right).
                                                                    \tag{5}
$$
No quotient by $Z$ is used.

## 5. Physical lower bound

Assume [`separatedStages`](MagneticSeparated/ApartLimit.lean).
For arbitrarily large $u$ choose $C$ as in §4. For each
$\epsilon>0$ the calibrated replacements with some common budget
$B_0$ of Localization (3) and the estimates in §§2–4 are required
on a recurrent set for the cutoff-first limit. The four-column
conditions hold for every separated choice in the interiors, at
the same held field for that stage. Choose $u$ first with
$M L^{-u}/(1-L^{-1})\le 1/4$, then $\epsilon=1/(8C^4)$.
This makes (5) at most $Z$. By (3)–(4) the corrected reading has
modulus greater than $Z$.

Use $a_0$ and $h$ for the physical
terminal spacing and source factor in Comparison §1. Localization
(3) and the interior buffer give cost $Kc$ for every corrected
column, with
$$
 K=\frac{e^{B_0}}{a_0^4 h^{-2}(\delta/2)} .
$$
By (1), $Z$ is less than $2K^2$ times the held original bare
pair density. For the final noise bound $y$, apply the
[relative final-step estimate](MagneticFermion/FermionNoise.lean)
to these two nonnegative densities. [At the original physical
normalization](MagneticSeparated/ApartBound.lean), then using the
common `localTest` limit for the two cells,
$$
 \operatorname{Im}\xi=0,\qquad
 \operatorname{Re}\xi\ge
 \frac{\exp(-8yn^4)}{2K^2\,\mathrm{cellVolume}(S,m)^2}>0 .          \tag{6}
$$
The [sector theorem](MagneticSeparated/ApartSector.lean) takes
(6) into the same continuum inputs as
[Comparison](MagneticComparison/CompareSector.lean). It proves
$v^2=\xi$, $2v\ne0$ and a positive spectral threshold under
those inputs. The unmarked estimate on P, the calibrated
interacting expansion and bounds in §4, the physical A/P source
identification and construction of the continuum sector with its
current and expansion hypotheses remain open here.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
