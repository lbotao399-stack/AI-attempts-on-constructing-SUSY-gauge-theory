# A sufficient comparison for sharp opposite-Weyl windows on the original retained rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **a7e8af46723c0a1bdd1ba3c8e949cfea551c8836**.

Use the massless adjoint SU(2) half-overlap of
[Four signs §§1–3](overlap_spin_limits_dec25.md),
blob **c6e4c1918bb588a343d9d1e9d32e0a35983d266a**.
Take the actual smooth gauge collar and Wilson weight,
periodic gauge links, all four antiperiodic fermion seams,
one Majorana field, the fixed positive-exponent orientation,
angle zero, trivial imposed center and the selected common
trajectory of [Vacuum §2 (9)](overlap_order_vacuum_dec26.md),
blob **1ef67351493cd6eb3b4f2c9c4fcc570035972204**.
Use the fixed four-box scheme and fixed odd $L$, at each fixed
selected physical period $d$, throughout the chosen sequence
$N=N_j$ after its onset. All estimates below are conditional
on the indicated analytic inputs, including the assumptions
of [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Rows §1 (1)–(2)](overlap_spectrum_rows_dec25.md)
  **57833aec8ec8d3a8493595afdc023e2ffb623b5b**.
* [Square (1)](overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.
* [Births (1)–(3)](overlap_window_births_dec27.md)
  **e8ac851cc4f28900c49ad6a8e7790190d3a6fef2**.
* [Mixed (2)](overlap_window_mixed_dec27.md)
  **d81a56bc8b44ddb2208da0238cea0840ec133e47**.
* [Sharp (1)–(4)](overlap_window_sharp_dec25.md)
  **4a3756fc61c04f5855131a077ab7aade2355d34b**.
* [Family §§1–3](overlap_mixed_family_dec25.md)
  **5f0685ba0bccbb970885783c60819db6a08d3579**.
* [Raw (1)](overlap_mixed_raw_dec25.md)
  **1472d13a89cda7dab7835c9006bd6b5e504d0ebb**.

## 1. The comparison test

Let $a=a_N$, $q=q_N\asymp a/(1+N)$ be the units in
Births. Let $B=B_{s,N}$ be the original substitution on the
retained rows of Family, for a fixed $s$. Fixed field factors
are allowed. We can stack all observing levels at most $s$,
as there are finitely many such rows, with constants depending
on $s,d$. Write $p_0$ for the original massless Pfaffian and
$d\mu$ for the unnormalized links with the actual conditional
gauge history, before this Pfaffian. The only divisor is
$\mathcal Z=\int p_0\,d\mu$. Write $\mathbb E_0$ for integration
with $p_0\,d\mu/\mathcal Z$ and restrict formulas with
$K=D^{-1}-1$ to invertible fields.

Here is a sufficient test for this particular two-row problem.
Use a random matrix $T$ of the same size as $B$ on these
same draws. It may depend on $N$, the observed level and
the actual links. It may mix spin inside each Weyl space.
Each of its rows must have the chirality of the corresponding
row of $B$. Define
$$
 \begin{aligned}
  R_N(T)^2&=\mathbb E_0\|T\|_2^2,\\
  J_N(F)&=\frac q{\mathcal Z}\int
        \sum_{\substack{f\ {\rm rows\ of}\ F\\
             e\ {\rm opposite\ coordinate\ lines}}}
                     P(f,e)\,d\mu .
 \end{aligned}
$$
Here $\|\cdot\|_2$ is the counting Hilbert–Schmidt norm.
Use the full two-pair coefficient $P$ of Rows, with the partner
$\bar f J_{\rm spin}$ and the sign of each chirality. A fixed
positive multiplicity in the spin sum costs only a constant.
Rows and Square imply
$$
       q\,\mathbb E_0\|F K\|_2^2\le J_N(F) .                         \tag{1}
$$
This includes every contribution to the right on the vacuum-null
strata. In particular a signed difference of rows goes **inside**
a pair before taking this positive reading. Mixed bounds $J_N(B)$,
although the comparison below only needs the smaller quantity
on the left in (1).

The two conditions are
$$
       R_N(T)^2=o(a),\qquad
       J_N(B-T)^{1/2}\big(R_N(B)+R_N(T)\big)/\sqrt q=o(1).          \tag{2}
$$
One may replace $J_N$ in the second condition by the left
side of (1). These are estimates on a comparison test.
The physical argument remains $B$ throughout.

## 2. Estimates on the actual sharp spaces

Let $E_c$ be the entire spectral projection of $|D|$ at a
distinct positive height $c$. For a centered reading write
$A_c(U,V)=U E_c K C^{-1}V^T$ in source order. Charge is unitary,
$E_c^T C=C E_c$, $K$ commutes with $E_c$ and $K C^{-1}$ is
skew. Thus $A_c(U,V)=-A_c(V,U)^T$. Using trace norm
$\|\cdot\|_1$, orthogonality on the **whole** spectrum and
Cauchy–Schwarz give
$$
 \begin{aligned}
 \sum_{c>0}\|A_c(U,V)\|_1
 &\le \sum_{c>0}\|U K E_c\|_2\|V E_c\|_2
   \le \|U K\|_2\|V\|_2,\\
 \mathbb E_0\sum_{c>0}\|A_c(B,B)-A_c(T,T)\|_1
 &\le J_N(B-T)^{1/2}(R_N(B)+R_N(T))/\sqrt q .                     \tag{3}
 \end{aligned}
$$
For the last line expand at one end at a time. Transpose the
term with the error at the second end before using the first
line. In particular this argument has no inverse cost at all
on the unchanged end.

On the positive heights $\|E_c K\|\le1/c$. Consequently at
**any** threshold $b>0$,
$$
 \boxed{\displaystyle
  \mathbb E_0\sum_{c\ge ab}\|A_c(B,B)\|_1\le
      J_N(B-T)^{1/2}(R_N(B)+R_N(T))/\sqrt q
                         + R_N(T)^2/(ab).}                         \tag{4}
$$
The corresponding contact $B E_c C^{-1}B^T$ on **all**
heights costs at most $R_N(B)^2$. This is $O_{s,d}(a(1+N)^p)$
for a fixed $p$ by the interval wave estimate in Births §1.
The unfiltered contact in Raw (1) and the equation and shared
noise prescriptions there stay in the original source order.

No Pfaffian ratio has been prescribed at a singular field.
For opposite Weyl rows, zero modes of each fixed chirality
occur in quaternionic pairs. A single row of each chirality
cannot saturate any nonzero kernel. The spectral projections
preserve chirality. For any two-row reading a positive-height
filter removes at least one possible zero-mode slot, so the
singular contribution of that filtered reading vanishes.
In the last assertion we used that a nonempty kernel has at
least two complex coordinates. One may keep a possible
saturated same-chirality word entirely at zero. This argument
does not require a universal four-divisibility assertion.

Under (2), for every fixed positive $b_0$ the complementary
high part tends to zero uniformly for $b\ge b_0$. The estimate
permits an arbitrary contraction of operator norm at most one
on the output **for each height on each draw**, and arbitrary
disjoint Borel partitions there. For the low part keep all
$0\le c<ab$ with the prescribed zero term. Including the
upper endpoint instead changes the answer by at most (4).
The low reading differs from the uncut one by $o(1)$, in
variation on the observed gauge arguments. Hence, on the
selection and test space where the original uncut Family
coefficient converges, the low reading has that very limit
at each fixed $b>0$. Then send $b$ down to zero. This order
of limits permits a nonzero bottom contribution and does
not identify it with the finite kernel.

No variation assertion on arbitrary phases **inside** the
low window follows. The observable at the uncut limit must
belong to its stated space. The estimate of the high
remainder permits additional bounded observations on a draw.

## 3. Quantitative version useful for changing the measured row

Write $B_{s,t}$ for the original part from $t$ down to $s$.
There is a fixed $p$ with
$$
 \|B_{s,t}\|^2\le C_s a_t(1+t)^p,\qquad
 R_N(B)^2\le C_{s,d} a (1+N)^p.
$$
The first estimate is deterministic and follows by multiplying
the bounds $L^{-1}\exp(z_j)$ for the squared step norms
and using $|z_j|\le C/(1+j)$ of Births. The observation has
fixed row count. Take $t=\lceil N^\theta\rceil$ with
$0<\theta<1$. Suppose one constructs an upper product
$T_{t,N}$ with
$$
 \begin{aligned}
 \|T_{t,N}\|^2
     &\le C(a/a_t)((1+t)/(1+N))^\gamma,\\
 J_N(B-B_{s,t}T_{t,N})
     &\le C_{s,d}(1+N)^M L^{-\kappa t}                             \tag{5}
 \end{aligned}
$$
for some fixed $\gamma,\kappa>0$ and finite $M$.
A bounded change of frame at level $t$ is allowed as part
of $T_{t,N}$. Then with $T=B_{s,t}T_{t,N}$ the second condition
of (2) holds faster than any power of $N^{-1}$. The first
holds with
$$
 R_N(T)^2/a \le C_{s,d}(1+N)^{-\gamma+\theta(p+\gamma)}
$$
by the fixed number of output coordinates. Take
$0<\theta<\gamma/(p+\gamma)$, increasing $p$ to a nonnegative
number if needed. This would give (4) even for $b$ decreasing
strictly more slowly than that power.

This reduction isolates the two estimates in (5).
Neither the bound on a charged pair alone nor the unfiltered
two-row limit gives (5). No change of scientific status is
requested here.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
