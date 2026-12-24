# Summing the dependence of two separated rotations over all lengths

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [laws (1)–(4)](overlap_zero_transfer_laws_dec24.md)
and [information (1)](overlap_zero_transfer_information_dec24.md)
through **91b98c3d3c384918c88855efae3a3552f71777a1**.
Here $P$ is translation invariant. Fix one axis and
$S=N$ for $N\le R^8$, $S=R$ otherwise. Test the same
links on all $M=N/S$ translates by multiples of $S$.
Write $\mathcal A=M N^3=V/S$ for their combined transverse
area. Put
$$
 L=\lceil\beta\ell^2\rceil,\qquad
 \delta=\beta^{-1/2},\qquad \eta=\beta^{-6/5}.
$$

## 1. Conditional divergence at a whole family of copies

For a union of link arrays $X$ write
$$
 d_P(X)=\mathbb E_P D_{\rm KL}\big(P(X\mid X^c)\Vert
                                  \mathbb P_{\rm g}(X\mid X^c)\big).
$$
Use the **full complement** of the indicated set. All these
costs are finite by laws (3) and the chain rule. For two
sets whose incident plaquettes are disjoint the reference
conditional factors, so
$$
 d_P(X)+d_P(Y)-d_P(X\cup Y)=I_P(X:Y\mid(X\cup Y)^c).                \tag{1}
$$
Indeed both marginal conditional divergences given the
joint exterior acquire the information once when the
sibling is added to their conditioning. Their sum plus
one information is the joint divergence.

Take any pattern of axial bonds of span $T$ on one
transverse parity, $L\le T\le S/64$. Its endpoints lie
in $[0,T]$ on a lift. Include all $M$ copies shifted by
multiples of $S$ in $X$. Let $Y$ be the translate of the
entire $X$ by $2T$ in the same direction. Then
$$
 \boxed{\begin{aligned}
 I_P(X:Y\mid(X\cup Y)^c)&\le C\mathcal A\eta,\\
 d_P(X)&\le C\mathcal A\delta\qquad (T=L).
 \end{aligned}}                                                     \tag{2}
$$
No connection between adjacent copies is asserted.

Let $2m$ be the largest power of two through $S/(4T)$.
Place $2m$ translates of the entire family at offsets
$2Ti$ for $0\le i<2m$. In each period $S$ their total
span is at most $S/2$. Denote the arrays by $X_i$.
Split indices successively by residue modulo $2^p$, beginning
at $p=0$. Each group divides into two residues modulo
$2^{p+1}$ until singleton indices are reached. The children
at this split have separation at least $d_p=2^p T$, including
across the last offset and the next copy. Their full
complement includes all other groups. By (1) the excess
$$
 \sum_{\substack{0\le i<2m\\\mathrm{offsets}}}d_P(X_i)
             -d_P\left(\bigcup_i X_i\right)
$$
is the sum of the informations at these divisions.
Regrouping first into the $m$ pairs $(2i,2i+1)$ shows
that the same excess is **at least** the sum of the
$m$ pair informations with each pair's full exterior.
Indeed by (1) the sum of the divergences of the pairs
dominates the divergence of their union. By translation
every pair information equals the one on the left in (2).

Divide the interleaved sum by $m\mathcal A$. The multiplier
of (1) of information at level $p$ is
$2^p/(m\mathcal A)\le16d_p/V$. There are at most
$C_B\beta$ levels, of which at most $C\ell$ have
$d_p<\beta^{12}$. The resulting bound is
$$
 C\left[
  \frac{S(h+\log V)}V+
  \sum_{\substack{p\\\mathrm{levels}}}d_p e^{-csd_p}
  +\beta r\ell K/V+\ell\beta r K/V+
                    \beta^2 r(\ell/\beta^6+1/V)\right]
                 \le C'\eta .                                      \tag{3}
$$
In fact $Sh/V\le C\beta^{-2}$, $S\log V/V\le4\log N/N^3$
and $sL/\ell\ge\ell\beta^{6/25}$. The first two degree
terms cost at most $C\ell^3\beta^{1+19/25-3-2\epsilon}$,
with $1+19/25-3=-31/25<-6/5$.
For $T=L$ restore the root divergence, bounded by
$CV\ell^C\beta^{-9/5}$ by laws (3). Its price divided by
$2m\mathcal A$ is at most $CL\ell^C\beta^{-9/5}\le C'\delta$.
All $2m$ singleton divergences are equal by translation.
This proves (2).

## 2. Spans and conditioning

Start with a window of $L$ consecutive axial bonds on
every line of one transverse parity. At each next height
use two previous patterns whose starting coordinates differ
by twice the previous span, so the new span is three times
as long. Take all the copies as above. A node of height
$p$ thus has span $T_p=3^p L$, with $2^p$ free windows
on each line. Its **rotation** is the ordered fundamental
product of all $T_p$ links on that line, including every
intervening connector. Fix a depth $k'$ with
$T_{k'}\le S/64$. The free variables of a node are exactly
the links of its windows on this parity in all copies.

Order the pairs (copy, transverse line) in any one common
order throughout this tree. For a node and one such pair
condition on the full complement of the node's free variables
and the entire free link lists of all earlier pairs in
the node. Average the divergence of its conditional rotation
from probability Haar in the field, over the pairs and
over nodes of height $p$, calling the result $\overline D_p$.
Define $\overline v_p$ in the same way for squared variation
distance to Haar, with distance the supremum over events.
Then
$$
 \boxed{\displaystyle
    \sum_{\substack{0\le p\le k'\\\mathrm{heights}}}\overline v_p
                        \le C\big[\delta+(k'+1)\eta\big].}          \tag{4}
$$

For the initial height the pure conditional factors over
the individual bonds. Its divergence cost for the actual
joint law is bounded by (2). For clarity, the further cost
of comparing each pure rotation density to Haar is the
one of [single lines §2](overlap_joint_lines_dec24.md),
blob **fd04219f4a25de5cde59dcc1c69b6b4f96993e6f**.
There (3) follows by the entropy inequality with the pure
exponential collar moment and translation of each face.
The same proof uses just laws (3) for $P$ and gives, with
$E_f=1-\operatorname{Tr}_{\mathbf2}U_f/2$ and
$s_f=1-\cos(4\arcsin(1/480))-E_f$,
$$
 \mathbb E_P\left[\mathbf1_{\{E_f\ge\tau\}}
                     (\beta+1/s_f)\right]\le C_\tau\ell^C\beta^{-9/5}
$$
for any fixed positive $\tau$ below the collar threshold.
On lines with at least half good bonds the pure product
density differs from one by at most
$C\beta^{3/2}e^{-cL/\beta}$ in supremum. Failure has
probability at most $C\ell^C\beta^{-14/5}$ by counting
failed staples. The positive log supremum on failure is
bounded by $C(1+\beta)$ plus $C$ times the sum of inverse
margins at the first bond on faces of deficit at least
a fixed $\tau$, by the first-bond ball estimate there.
Its expectation on failure is at most $C\ell^C\beta^{-9/5}$.
Apply the chain rule to the link lists in order, contract
each conditional divergence to its product and add the
log supremum costs. Since there are $\mathcal A/2$ pairs,
$\overline D_0\le C\delta$. Pinsker gives the initial
variation bound. Finite divergence here follows also when
the density vanishes on a set of positive pure probability.

For a parent, at the parent conditioning just specified,
apply [rotation loss (1)](overlap_thermal_probe_rotation_dec24.md),
blob **85283e86e754d10f98d2bae6913ba3444ab9df4b**,
to the child products and the fixed intervening connector.
The two marginal divergences at this conditioning are
bounded **in expectation** by the corresponding child
divergences. Indeed each child conditioning reveals all
of its sibling in addition to the earlier lists. Use
convexity relative to Haar. The sum over pairs of the
conditional mutual informations of the two products is
bounded by the information between the full two children
given the parent exterior. For child lists $U_i,V_i$
at pair $i$ and exterior $W$, data processing first
retains just these lists. Then
$$
 \begin{aligned}
 I(U:V\mid W)
 &=\sum_{\substack{i\\\mathrm{ordered\ pairs}}}
       I(U_i:V\mid W,U_{<i})\\
 &\ge\sum_{\substack{i\\\mathrm{ordered\ pairs}}}
       I(U_i:V_i\mid W,U_{<i},V_{<i}).
 \end{aligned}
$$
Use (2) for the left side. The parent product has finite
conditional divergence by the same inequalities and
Haar preservation of multiplication with one factor kept.
Thus for $p\ge1$,
$\overline v_p\le C(\overline D_{p-1}-\overline D_p+C'\eta)$.
Telescoping proves (4). No conditioning on a further
unrevealed variable was added to the variation term.

## 3. A local consequence when $M>1$

At a specified node we can retain only one copy of its
lines and condition outside its windows on all links in
an axial neighborhood of span at most $S/2$ containing
the node and missing every other copy. Keep earlier
reveals in that copy. The squared Hilbert–Schmidt norm
of the conditional mean adjoint rotation can only decrease
in expectation, by conditional Jensen. Each entry has
zero Haar mean and modulus at most one, so its squared
matrix norm before this deletion costs at most $36$ times
the squared variation. For averaging this bound use a
random order with law invariant under cyclic shifts of the
copies, for example a uniform permutation within prescribed
transverse classes, independent of the field and common
throughout the tree. Translation by $S$ permutes the
copies cyclically, so the expected bound for any prescribed
copy equals the average. At equal height the same holds
for nodes by axial translation. For $M=1$ use the whole
exterior directly. In particular (4) can be used to center
short lists on a long torus without conditioning one copy
on the free links of all other copies.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
