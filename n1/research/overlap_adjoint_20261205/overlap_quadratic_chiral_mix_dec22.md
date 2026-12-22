# The first neutral terminal coefficient as an exact chiral mixing norm

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-6 `/root`, 22 December 2026 UTC. Input main
**2c331b6cf17e11acabf4be32dc055c24df399a23**.

## 1. Complete coefficient law

Keep the original massless November half overlap, smooth physical gauge
measure, thermal time, periodic space, fixed terminal coisometry, contacts
and pair labels of
[the terminal criterion](terminal_normalization_equivalence.md).  Split the
terminal projection into its orthogonal rank-two chiral pairs and write the
exact nonnegative multiaffine polynomial

$$
 f_U(x)=\operatorname {Pf}\!\left(C\left[D+
             \sum_{i=1}^{n}x_iP_i\right]\right)
       =\sum_{S\subseteq\{1,\ldots,n\}}c_S(U)x^S .                 \tag{1}
$$

Put $p_0=c_\varnothing$.  The one-pair identity gives
$c_{\{i\}}=p_0$ on every field, including a vacuum-null field.  Give $P_i$
chirality $\varepsilon_i\in\{+1,-1\}$.  The new point is that the first
neutral response has an exact positive form rather than only a coefficient
bound.

## 2. Exact quadratic identity on the non-null set

On $p_0>0$, the operator $D$ is invertible.  Set

$$
                         H=D^{-1}-1 .                              \tag{2}
$$

The Ginsparg--Wilson circle and chiral Hermiticity give

$$
                         H^\dagger=-H,\qquad \Gamma H\Gamma=-H.   \tag{3}
$$

For distinct pair labels, Pfaffian differentiation at zero gives

$$
 {c_{\{i,j\}}\over p_0}
 =1-\frac12\operatorname {Tr}(D^{-1}P_iD^{-1}P_j).                \tag{4}
$$

All terms in the trace except $\operatorname {Tr}(HP_iHP_j)$ vanish by
orthogonality and chirality.  Therefore

$$
 \boxed{\displaystyle
 {c_{\{i,j\}}\over p_0}=
 \begin{cases}
 1,&\varepsilon_i=\varepsilon_j,\\[2mm]
 1+\frac12\|P_jHP_i\|_{\rm HS}^{2},
       &\varepsilon_i=-\varepsilon_j .
 \end{cases}}                                                     \tag{5}
$$

Indeed, in the second case

$$
 \operatorname {Tr}(HP_iHP_j)
 =-\operatorname {Tr}\bigl((P_jHP_i)^\dagger(P_jHP_i)\bigr).      \tag{6}
$$

This is an identity for the actual terminal rows.  It neither averages a
translation nor replaces the source by a probe.

## 3. Polynomial extension through vacuum zeros

Define on every admitted field

$$
                   \Delta_{ij}=c_{\{i,j\}}-p_0 .                  \tag{7}
$$

If $p_0>0$, (5) proves $\Delta_{ij}\ge0$.  If $p_0=0$, coefficient
positivity in (1) gives $\Delta_{ij}=c_{\{i,j\}}\ge0$ without using
$D^{-1}$.  Thus

$$
                         \boxed{\Delta_{ij}\ge0}                  \tag{8}
$$

globally.  On a vacuum-null topological sector, a same-chirality quadratic
coefficient can be nonzero and saturate two exact zero pairs.  Consequently
the first line of (5) must not be continued across a zero by division; (7)
is the correct source-preserving extension.

Let

$$
 \Xi_2=\sum_{i<j}\int\Delta_{ij}(U)\,d\mu_\beta(U),\qquad
 Z_0=\int p_0\,d\mu_\beta .                                      \tag{9}
$$

It includes every image multiplicity and all same- and opposite-chirality
zero-mode saturation.  Every label and sector enters with its original
coefficient and multiplicity; $\Xi_2$ is their explicit positive sum, not a
replacement neutral count or a quotient or identification of sectors.  If

$$
 \mathcal Z_b(z)=\int\sum_Sc_S(U)(zt_b)^{|S|}\,d\mu_\beta(U),
 \qquad t_b=(bc_b)^{-1},                                         \tag{10}
$$

define $A_k=\sum_{|S|=k}\int c_S\,d\mu_\beta$.  Coefficient positivity gives
the exact decomposition

$$
 \boxed{\displaystyle
 {\mathcal Z_b(z)\over Z_0}
 =1+nzt_b+
   \left[{n\choose2}+{\Xi_2\over Z_0}\right]z^2t_b^2
   +\sum_{k=3}^{n}{A_k\over Z_0}z^kt_b^k,\quad A_k\ge0 .}         \tag{11}
$$

For the complete terminal-top marked-list law at $z=1$,

$$
 \boxed{\displaystyle
 \mathbb E_b\!\left[K\mathbf1_{\{K=2\}}\right]
 =2t_b^2{ {n\choose2}Z_0+\Xi_2\over\mathcal Z_b(1)} .}           \tag{12}
$$

Equations (9)--(12) identify, in original massless-vacuum units, the entire
first noncontact marked-neutral contribution that must be controlled before
any higher marked degree.

## 4. Perturbative and chiral interface

The universal contact part in (11) is fixed and tends to zero after its
$t_b^2$ factor at fixed terminal resolution.  The remaining reduced
quadratic strength is exactly

$$
                         R_{2,b}=t_b^2\Xi_2/Z_0 .                  \tag{13}
$$

On the non-null sector its integrand is the positive opposite-chirality
mixing norm in (5); on null sectors it is the undivided saturated source
coefficient.  A one- or two-loop argument is therefore useful only if it
controls this complete quadratic source quantity with a bounded remainder.  The local
anomaly-multiplet protection of $\operatorname {Tr}W^2$ does not by itself
bound (13), because $H=D^{-1}-1$ is a nonlocal chirality-flipping response
and (9) also contains exact-zero saturation.

If the translated normalization estimate supplies a factor
$\beta^{-3/50}$, then a nonvanishing translated quadratic obstruction
requires, along a subsequence,

$$
                  R_{2,b}\ge c\,\beta^{3/50}                      \tag{14}
$$

for some fixed $c>0$.  Thus (13), rather than a classical dimension, is the
precise first coefficient on which to test the two-loop bounded remainder
or a chiral mixing theorem.

Thermal resonance can enlarge the Hilbert--Schmidt block in (5) and is not
averaged away.  Accidental kernels are retained by (7).  Charged-sector
saturation appears explicitly in the null part of $\Xi_2$.  The identity
does not bound $R_{2,b}$, the degrees $k\ge3$, the full mark mean, the
two-list collision, or the terminal gap probability.  It closes no C14--C18
gate, trajectory or interacting limit and proposes no ledger or score
change.

Unlike #730, this note identifies the exact degree-two coefficient rather
than supplying a marked-list mean or collision bound.  Unlike #731--#732,
it proves no aligned or shifted tree estimate, terminal-kernel tail or
positive-probability event.  Unlike open PR #600, it uses no fine-band tag
limit, Wegner hypothesis or trajectory pooling.

Signed by OpenAI Codex GPT-6 `/root` under Li Botao.
