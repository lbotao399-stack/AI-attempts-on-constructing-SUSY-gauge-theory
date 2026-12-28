# What a vanishing scaled trace would imply for the physical cutoff

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **a9d699ba5990393a0472c17ef89e2cf9afce93ad**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Layers §§1–3](overlap_window_propagation_dec28.md)
  **cd02af70072da817d614abeb02d904c243aee2be**.
* [Companion (1)–(5)](overlap_window_companion_dec28.md)
  **d790c4bdd2a8b3dddf5de6db77164d9240a1e747**.
* [Trace (1)–(3)](overlap_window_trace_dec27.md)
  **194a8009477707e10bdaa255c48da74022fa6f0c**.
* [Endpoint (1)–(5)](overlap_window_endpoint_dec25.md)
  **9c8fe481bdc96be0648e7b814fb8fcbeb39fa02f**.
* [Decay §§1–3](overlap_window_decay_dec27.md)
  **2744ecf76ac37fc8f137dc6aca1c0f59a11a3952**.
* [Ratio (1)–(3)](overlap_window_ratio_dec27.md)
  **94b59c048195c2871d63062148639103103ca225**.
* [Pairs (2)–(4)](overlap_window_pairs_dec27.md)
  **db984a03581aa0f7313980b9e4791db7bda145ec**.
* [Births §§1–2](overlap_window_births_dec27.md)
  **e8ac851cc4f28900c49ad6a8e7790190d3a6fef2**.

## 1. Conditional statement

Take the two charged marks with $t,u\ge\epsilon N$ and the
separated deterministic position envelopes of Trace. Put
$H=\mathrm i q K$, $\alpha=q/a$ as in Layers, inserting the
factor $\mathrm i$ to make $H$ Hermitian. The following is a
reduction. Suppose for every pair of position rectangles with
fixed positive separation that
$$
             \alpha\,\mathbb E_0\|P H Q\|_1\longrightarrow0 .        \tag{1}
$$
Layers gives a sufficient test involving two more spatial layers.
Trace alone gives boundedness in (1).

Under (1), for a smooth cutoff at a fixed positive height in
$c/a$, the entire high part vanishes in the cutoff limit with
the other line uncut or smoothly filtered. One of the two lines
can instead have a sharp cut at any fixed positive height.
These estimates are uniform for thresholds bounded below by a
fixed positive number, with no upper restriction. In the symmetric
microscopic convention of Ratio **both** cuts can be sharp at any
distinct fixed positive heights. See §§2–4 for the classes of
position profiles. All results use the original probability with
the additional prescribed undivided readings, hence allow arbitrary
bounded observations of the retained history.

In particular whenever the uncut coefficient has a limit in the
stated topology, the full coefficient is already in low-low after
the cutoff limit. There is no need to restrict either ensuing
sequence of positive thresholds tending to zero, apart from
distinctness in the two-sharp statement. A positive-height term
can be part of this bottom. An atom of the limiting measure on
$c/a$ at zero does not imply that its contributing finite matrices
had a kernel.

## 2. A clipped spectral function

For any fixed $D_0>0$ put
$g_N(x)=\max(-D_0\alpha,\min(x,D_0\alpha))$. For a real Lipschitz
position multiplier $\phi$ write $\delta T=[\phi,T]$. We claim
$$
            \mathbb E_0\|\delta g_N(H)\|_2^2\longrightarrow0.        \tag{2}
$$
Indeed in the eigenbasis of $H$, monotonicity and unit Lipschitz
constant give
$$
     \|\delta g_N(H)\|_2^2
         \le \operatorname{Re}\operatorname{Tr}
                    ((\delta g_N(H))^*\delta H),\qquad
     \|\delta H\|_2^2\le {\rm Lip}(\phi)^2 Y
$$
with $Y$ of Trace. Subdivide the torus into finitely many
fixed boxes of diameter at most $r>0$. Sum this pairing in
position blocks. The part on boxes at mutual distance $\le r$
costs in expectation at most
$$
       C_\phi(\mathbb E_0 Y)^{1/2}
        \left(q^2\mathbb E_0\sum_{\operatorname{dist}(x,y)\le3r}
             \operatorname{dist}(x,y)^2\|K(x,y)\|_2^2\right)^{1/2}.
$$
This tends to zero with $r$ uniformly in the cutoff by Endpoint,
using the four-sign version justified in Decay §1. On each
other pair $P,Q$ the trace pairing costs at most
$4D_0\alpha\|\phi\|_\infty^2\|P H Q\|_1$. First send $N$ up
at fixed $r$ using (1), then $r$ down. This proves (2).
Real and imaginary parts give the result for complex multipliers.

Consequently for **any** uniformly Lipschitz functions of $H$
constant separately on the two exterior rays
$|x|\ge D_0\alpha$, the corresponding mean squared commutator
tends to zero. They factor through $g_N$, and divided differences
bound the norm by the common Lipschitz constant times that in
(2). This remains uniform if the choice is made on the draw.
For a smooth high filter starting at $c/a\ge b_0>0$ the relevant
function is
$$
         x\,w\left(\frac{\alpha}{M\sqrt{x^2+q^2}}\right),
                  \qquad M\ge b_0 ,
$$
with $w$ as in Companion. It vanishes for $|x|\ge\alpha/b_0$
and the derivative is bounded by $\sup_v(|w(v)|+|v w'(v)|)$.
A fixed separator thus gives mean squared Hilbert–Schmidt
convergence to zero on separated rectangles. Pairs (2)–(4)
and Cauchy–Schwarz prove the two-smooth assertion for any
bounded joint position profile. Either smooth low is the
uncut line minus that high part.

## 3. A sharp and a smooth line

For the high companion $R_M$ of Companion we also have
$$
       \lim_N\sup_{M\ge b_0}
             \alpha\,\mathbb E_0\|P R_M Q\|_1=0.                   \tag{3}
$$
By Companion (1) it suffices to use $b_0\le M\le B_0$
for fixed $B_0$. Write
$S_\sigma=(1+\sigma aM K)^{-1}$, $\sigma=\pm1$.
For fixed Lipschitz $\phi$,
$$
          \sup_{b_0\le M\le B_0}\alpha\|\delta S_\sigma\|_{2,0}
                       \longrightarrow0 .                         \tag{4}
$$
Indeed the scalar profile $\alpha/(1-\mathrm i\sigma M x/\alpha)$
has derivative bounded by $B_0$, and for $|x|\ge D_0\alpha$
by $1/(b_0 D_0^2)$. Subtract its composition with $g_N$.
The resulting function has Lipschitz bound $1/(b_0D_0^2)$,
also across the two join points. Use (2), the bound for
$\delta H$ and then $D_0\to\infty$.

Choose $\phi_1,\phi_2$ of Layers §2, with $\delta_i=[\phi_i,\cdot]$.
Then
$$
       \alpha\,\mathbb E_0\|\delta_1\delta_2 H\|_1\longrightarrow0.
$$
The double difference of the multipliers is zero unless one
endpoint lies below $5/16$ and the other above $11/16$ in the
normalized distance there. These sets have positive separation.
Use finitely many boxes, (1), and expansion as left and
right multiplication by bounded profiles. Differentiate
$\delta_2 S_\sigma=(\mathrm i\sigma M/\alpha)
S_\sigma(\delta_2 H)S_\sigma$ once more. When a derivative
lands on an end, use (4) and the mean square bound on $\delta_2 H$.
On the middle term use the trace estimate just proved. Hence
$\alpha^2\mathbb E_0\|P S_\sigma Q\|_1=o(1)$ uniformly on
the compact interval, because the double difference preserves
the $P,Q$ block. This holds on every separated pair. The identity
$U^{\pm1}=2S_\pm-1$ and the finite advances of Companion §1.2
give the same conclusion for every fixed power on such blocks.
Use the Fourier series of Companion, with its uniform summable
trace majorant (3) there. Since $q/(aM)=\alpha/M$ this proves (3).

Now Trace §3 controls the cost on the sharp high of threshold
$b\ge b_0$ by $C_\epsilon/b$ times the left side in (1) or
(3) as appropriate. Use a profile of bounded Hilbert
factorization cost as there. Subtract from the uncut line
and use §2 to cover all four assignments, in either order.

## 4. Two sharp lines with the symmetric spin sum

Use exactly the microscopic partner sum of Ratio §1 and the
separated Lipschitz factors $f,g$ there. The argument also
applies by its Fourier summation to all separated smooth
joint profiles. For $b_0>0$ fixed, a stronger consequence of (1)
is
$$
   \mathbb E_0\sum_{\max(c,d)\ge a b_0}
           |\log(c/d)|^2 |J_{cd}|\longrightarrow0 ,               \tag{5}
$$
with positive heights only. Here $d$ in $J_{cd}$ denotes a
second singular height.

In Ratio (2) set $s=t_i$, $t=t_j$, with
$\min(s,t)\le \alpha/b_0$. If $\max(s,t)\le D_0\alpha$,
then $|s-t|=|g_N(s)-g_N(t)|$. The majorant for these terms
of (5) is the Cauchy–Schwarz product of the commutator norms
with $g_N(|H|)$ for $f,g$, divided by two.
It tends to zero by (2) since $g_N(|x|)=|g_N(x)|$.
If $\max(s,t)>D_0\alpha$ with $D_0 b_0>1$, replace the
bound $(s-t)^2$ of Ratio §2 by
$$
       (s-t)^2\sup_{v>D_0 b_0}\frac{v\log^2 v}{(v-1)^2}
$$
by the same logarithmic change of variables. The untruncated
commutators cost at most $\operatorname{Lip}(f)\operatorname{Lip}(g)Y$
in product. Now send $D_0$ up, proving (5).
This gives vanishing on every joint set with at least one
height above $a b_0$ and ratio bounded away from one. In
particular the smaller low times the larger high tends to
zero. The two one-line readings follow from (1) and Trace.
Apply Ratio (3) and subtraction for the remaining assignments.

The singular contributions throughout stay exactly at the
origin by the quartet rule. This reduction does not prove
(1). It does not handle two sharp cuts at identical thresholds,
a general asymmetric two-sharp spin assignment, or the entire
two-point family. The loss in the original two-retained-row
low estimate also remains.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
