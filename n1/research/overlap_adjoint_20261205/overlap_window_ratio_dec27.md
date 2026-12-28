# Two distinct sharp thresholds on the microscopic charged pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input **3c224c115238f14636d60ee7cc8986a7efe54bb3**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Jump §§1–4](overlap_window_jump_dec27.md)
  **d6019596a00ea041b45db95613308e755c1307c0**.
* [Trace §§1–3](overlap_window_trace_dec27.md)
  **194a8009477707e10bdaa255c48da74022fa6f0c**.
* [Pairs (1)–(4)](overlap_window_pairs_dec27.md)
  **db984a03581aa0f7313980b9e4791db7bda145ec**.
* [Bands §§1–2](overlap_window_bands_dec25.md)
  **24801a6b77d501192ade4c287d3d185c4651a5b4**.
* [Endpoint (5)](overlap_window_endpoint_dec25.md)
  **9c8fe481bdc96be0648e7b814fb8fcbeb39fa02f**.
* [Fine measures (1)–(2)](overlap_charged_measures_dec25.md)
  **c95dc4d0c3ae2887d4650edd39ced0b3a5014bcc**.
* [Rows (1)–(2)](overlap_spectrum_rows_dec25.md)
  **57833aec8ec8d3a8493595afdc023e2ffb623b5b**.
* [Exterior §1](overlap_spectrum_exterior_dec25.md)
  **fb94676393851a3b4e089dc5dd2e883c0c5c85b0**.

## 1. The symmetric spectral coefficient

Use the two actual charged insertions of Fine measures (1)
at birth $N$ on the original fitted history. Keep the full
three-color sum, both spin partners, and opposite chirality
signs. Take complex Lipschitz profiles $f,g$ on the position
torus, at positive distance from one another. For the joint
extension to smooth profiles see §3. Work before the gauge
integration, on the invertible set. Use $\mathbb E_0$ with the
same denominator as in Trace. Use the prescribed kernel rule
in addition.

Let $J_{cd}$ be the coefficient of Pairs (4) with the first
ordered line at $c$ and the second at $d$ **averaged with
the assignment in the opposite order**. Here $c,d$ stand
for height labels that may take the same value,
and period constants below may depend on the fixed physical
side. Equivalently take the symmetric bilinear polarization of
the test obtained by using the same filter on both lines. No
sign change is made in the determinant. In particular summing
over all ordered $c,d$ gives the original unfiltered coefficient.
There is no assertion about the antisymmetric part of two
different ordered filters.

**Theorem 3.** In this convention
$$
     \sum_{c,d>0} |\log(c/d)|^2 |J_{cd}|
             \le \tfrac12 {\rm Lip}(f)\,{\rm Lip}(g)\,Y             \tag{1}
$$
with $Y$ from Trace §2 using the physical torus maximum distance.
The estimate holds on every invertible draw. For singular
fields put all the weight at $(0,0)$ as in Trace §3 and set
the factor there to zero. In particular, for every fixed
$\rho>1$ there is a uniform absolute bound for *arbitrary*
joint weights of modulus at most one supported on
$\max(c/d,d/c)\ge\rho$ on positive heights. The bound is
$C_{f,g}/(\log\rho)^2$ after integration. It includes a
choice of phases before integration, multiple heights, and
link-dependent subsets of the indicated region.

## 2. Proof of the weight

Let $\sigma$ denote the sign of the first mark and put
$R=i q_N K$ as in Pairs. It is Hermitian and exchanges Weyl
spaces. Use a singular value decomposition of its block from
$-\sigma$ to $\sigma$, omitting zero singular values. Use
orthonormal columns $u_i,v_i$ on the two sides and write
$$
    R_{\sigma,-\sigma}=\sum_i t_i u_i v_i^*,\qquad
    t_i=q_N\sqrt{1-c_i^2}/c_i .
$$
The height of both vectors is $c_i$, by $R^2=q_N^2(|D|^{-2}-1)$.
Height one has zero crossing coefficient. For $F,G$ multiplication
by the sampled scalar profiles on the **whole** fine space, put
$A_{ji}=\langle u_j,F u_i\rangle$ and
$B_{ij}=\langle v_i,G v_j\rangle$.

We claim
$$
      J_{cd}=\tfrac12\sum_{i:c_i=c,\ j:c_j=d}
                       t_i t_j A_{ji} B_{ij}.                      \tag{2}
$$
For one pair of spin lines the crossing matrix at a single
height has the partner form of Rows (1), with entries
$(z_c,w_c)$ on the first row and
$(-\bar w_c,\bar z_c)$ on the second. The two complete-line
signs remove the minus on the crossing determinant.
The ordered test at $c,d$ gives
$z_c\bar z_d+w_c\bar w_d$. Averaging the two assignments
gives half the matrix Hilbert–Schmidt pairing of the two
blocks. The conjugation is on matrix entries before multiplication
by the profiles, so these may be complex. The full partner
sum at the second site removes $C^{-1}$ by unitarity. The
common factor $i$ in $R$ cancels with its conjugate and each
factor of $q_N$ has been included. Equivalently one can
polarize Fine measures (2) at two real single-height filters
before applying the profiles. Summation yields
$\tfrac12\operatorname{Tr}(F R_{c;\sigma,-\sigma}
 G R_{d;\sigma,-\sigma}^*)$, with $R_c=E_cR$. Expanding this
trace gives (2). In particular the answer is basis independent
in each multiple space.

For positive $s,t$,
$$
           st\,|\log(s/t)|^2\le(s-t)^2 ,
$$
since $|x|\le 2|\sinh(x/2)|$ with $x=\log(s/t)$.
The logarithmic derivative of $q_N/\sqrt{t^2+q_N^2}$
with respect to $t$ has absolute value at most one when
both variables are in logarithmic coordinates. Hence
$t_i t_j|\log(c_i/c_j)|^2\le(t_i-t_j)^2$.
In the two bases the two differences needed for
Cauchy–Schwarz are entries of commutators with $|R|$.
The spectral divided differences of absolute value are
bounded by one. Thus
$$
 \begin{aligned}
 \sum_{i,j}(t_i-t_j)^2 |A_{ji}|^2
   &\le\|[|R|,F]\|_2^2\le\|[R,F]\|_2^2
     \le {\rm Lip}(f)^2 Y .
 \end{aligned}
$$
The $v$ basis and $G$ give the second bound. Inserting them
in (2) proves (1). No choice of phases in the trace changes
the estimate. In particular the input controls the variation
before any angular or gauge average.

## 3. Selection at unequal cuts

On the same type of common further selection as in Jump,
write $J(U,V)$ for the limiting measure on the observed
history with the two indicated spectral filters in $c/a,d/a$.
Use $L_b$ of Jump for the low indicator and $H_b=1-L_b$
for its complement. Use either convention at each threshold.
We claim existence against every bounded Borel observation
for all four assignments at **every pair of distinct positive
thresholds**. In this assertion include every separated smooth
joint profile and any countable list of the separated Lipschitz
products in §1.

First take the complex measures with the factor
$\log^2(c/d)$ from (1), retaining their absolute majorants
and both heights on $[0,\infty]^2$ in the physical units.
Keep each period and fixed output level. As in Jump §2 the
projections of the positive majorants to history are bounded
by a constant times the convergent sequence of Pairs §3.
Select the two positive height marginals weakly, mark their
atoms and choose the readings on the countable rectangles
with marked and dense endpoints, including the choices of
each face. The strip argument on both axes gives all endpoints
against the countable algebra of history tests, then against
bounded Borel observations by the same $L^1$ approximation.
Use the absolute majorants as additional positive readings
throughout this argument.

For $0<b<B<\infty$ the smaller low against larger high is
contained in $[0,b]\times[B,\infty]$. On this rectangle the
factor $1/\log^2(v/w)$ is bounded and continuous, extended
by zero at $v=0$ or $w=\infty$. Thus uniform approximation
on a finite grid gives $J(L_b,H_B)$, including the exact
endpoint conventions. By Jump applied to both ordered
placements we have $J(L_b,1)$ and $J(1,L_B)$. Now use
$$
             J(L_b,L_B)=J(L_b,1)-J(L_b,H_B) .                     \tag{3}
$$
Subtraction from the one-line readings and from the unfiltered
value gives all other choices. Symmetry covers the other order.
The four-slot saturation at zero obeys these identities, since
it is entirely in the low-low term. Equal signs admit just the
singular term of Fine measures §1.

For smooth tests use a finite sum on separated rectangles
with smooth cutoff factors in the two coordinates equal to
one on the supported pieces, followed by Fourier expansion
of each piece. The separated products at frequency $k$ have
Lipschitz costs at most $C(1+|k|)^2$ in (1). Every smooth
profile has a summable expansion against this weight.
A countable choice of the rectangles, nested supports, cutoff
functions and Fourier terms suffices for all such profiles.
This proof does not use a Lipschitz bound for an indicator in
position.

## 4. The shrinking lower edges and the large upper edges

On the selected limits,
$$
      \lim_{\substack{b,B\downarrow0\\ B\ge \rho b}}
         \|J(L_b,H_B)\|_{\rm TV}=0,\qquad
      \lim_{\substack{b,B\to\infty\\ B\ge \rho b}}
         \|J(L_b,H_B)\|_{\rm TV}=0
                         \quad(\rho>1).                            \tag{4}
$$
Here the rates are independent apart from the stated ratio.
To see the first assertion let $w=d/a$. For fixed $\delta>0$
and $b<\delta$, the part $w\ge\delta$ costs at most
$C/|\log(b/\delta)|^2$ by (1). The part $B\le w<\delta$ is
bounded in the limit by $(\log\rho)^{-2}$ times the mass of
the weak limiting second positive marginal on $(0,\delta]$.
Indeed first keep $B$ positive and use the closed interval
$[B,\delta]$, then discard its lower endpoint restriction
only to the extent of allowing **positive** $w$. A possible
atom at zero is excluded. After $b,B$ go to zero send
$\delta$ down to zero. At the other end use $v=c/a$.
The part $v\le D_0$ costs at most $C/\log^2(B/D_0)$ for
$B>D_0$. On $D_0<v\le b$ use the first positive marginal
on $[D_0,\infty)$ excluding the point at infinity. Send
$D_0$ to infinity last. Each scalar inequality holds for
every history observation of modulus at most one and hence
bounds variation. Fourier summation uses the uniform
$(\log\rho)^{-2}$ bound.

Combining (3)–(4) with Jump gives a sharp shrinking-window
answer on the following domain. For almost every starting
point on any prescribed geometric grid in Jump §1, take
two distinct indices tending to infinity in arbitrary order.
Then low-low has the one-line smooth bottom, the two mixed
assignments tend to zero, and high-high has the unfiltered
value minus that bottom. This holds against every bounded
history observation. One may fix any finite union of the
countably many good grids if the smaller and larger
thresholds have a fixed factor gap as in (4). In fact
(3) uses only the smaller one-line low reading, and the other
one-line low reading is needed for the remaining assignments.
At the upper edges tending to infinity, the one-line high
terms vanish for arbitrary rates by Trace, and (4) gives the
uncut low-low limit under the fixed ratio condition.

For comparison, the whole family has a finite integrated
estimate across unequal cuts even when their ratio approaches
one. For the Lipschitz products of §1,
$$
   \int_{z<z'} \|J(L_{\exp z},H_{\exp z'})\|_{\rm TV}
       \,dz\,dz'
      \le \tfrac14 {\rm Lip}(f){\rm Lip}(g)\,
                    \liminf_N \mathbb E_0 Y .                       \tag{5}
$$
At finite cutoff the area contributed by a pair $c<d$ to
the left side after absolute majorization is
$\log^2(d/c)/2$. Use (1), then Fatou as in Jump §3.
The finite-cutoff version holds with its own expectation
on the right. The diagonal of thresholds is not included
in this area argument.

This proves a two-cut result for the symmetric microscopic
reading, with no regularization of either step at the
distinct fixed heights. It leaves identical thresholds,
arbitrary sharp lower sequences off the stated domain,
general two-filter ordered slots and the other physical
generators open. The result gives no change of grade.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
