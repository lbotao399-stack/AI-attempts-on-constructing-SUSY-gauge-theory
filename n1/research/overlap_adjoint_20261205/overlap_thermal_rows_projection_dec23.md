# Vanishing low-mode weight on the transported gluino sources

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14, D01 and D02. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the physical rows and transverse event (1)](overlap_thermal_rows_transverse_dec23.md)
at **06baead08766d00c1095fa61507dce173c74e837**.

## 1. Removing the neighborhoods of large plaquettes

Write $t=\beta^{-1/10}$, $r=\lceil1/t\rceil$ and
$\Pi_t=\mathbf1_{[0,t]}(|D|)$ for the spectral projection of
$|D|=(D^\dagger D)^{1/2}$, **including its kernel**.
On the same event for every allowed column $v$,
$$
      \boxed{\displaystyle \|\Pi_t v\|_2\le C d^2\beta^{-3/50}.}       \tag{1}
$$
The estimate also holds after a unit spin transformation acting
before projection. In particular it applies to $C^{-1}v$ since
the original charge is unitary and commutes with the transports.

For $W(x)$ equal to thirty times the maximum adjoint plaquette
chord within distance four as in [the localized estimate (3)](plaquette_low_mode_count.md),
the counting norm and the localized Wilson form give
$$
 \sum_{x\ {\rm sites}} W(x)^2\le C V/\beta,\qquad
 \tfrac12\sum_{\nu\ {\rm four\ directions}}\|(1-T_\nu)w\|_2^2
       \le14\|Dw\|_2^2+\langle w,Ww\rangle .
$$
Indeed the adjoint chord is at most twice the fundamental
chord, its square at most $8 E_p$ and each face enters only
boundedly many neighborhoods. Put $\mathcal B=\{x:W(x)>t^2\}$.
Its $r$-neighborhood contains at most $C r^4 V/(\beta t^4)$
sites by the first inequality and the graph ball count.
With $\chi(x)=\min(1,\mathrm{dist}(x,\mathcal B)/r)$, taking
one everywhere if the set is empty,
$$
    \|(1-\chi)v\|_2\le C d^2 r^2/(\sqrt\beta\,t^2)
                    \le C d^2\beta^{-1/10}.
$$
Only the bounded input column is charged by the volume of the
discarded region. No pointwise bound is imposed on its projection.

## 2. The estimate on the low space

For any unit column $\psi=\Pi_t\psi$, put $w=\chi\psi$.
The commutator $[D,\chi]$ has norm at most $C/r$.
Indeed $H$ has range one and $1/2\le H^2\le49$.
The binomial series of $(H^2)^{-1/2}$ in $1-H^2/49$
has coefficients bounded by one and the latter operator
has norm at most $97/98$. Each term of the sign series has
range at most twice its order plus one. Thus $D(x,y)$ has
norm at most $C e^{-c\,\mathrm{dist}(x,y)}$, uniformly on
the torus. Multiply by $\mathrm{dist}(x,y)/r$ and sum over
either endpoint, using the polynomial graph ball count.
Consequently
$$
 \|Dw\|_2\le t+C/r,\qquad
 \|(1-T_\nu)w\|_2\le C t,\qquad
 \|(1-K_h^\dagger)w\|_2\le C h t .
$$
The second bound uses $W\le t^2$ on the support of $w$.
The third telescopes a word of at most $3h$ unitary shifts
against the identity, with unshifted $w$ on the right of
each difference. Commutativity of different shifts is
unnecessary. Hence
$$
 \begin{aligned}
 |\langle\psi,v\rangle|
   &\le \|(1-\chi)v\|_2+\|(1-K_h^\dagger)w\|_2\|v\|_2+\|K_h v\|_2\\
   &\le C d^2\big(\beta^{-1/10}+h t+h^{-3/2}+\beta^{-1/12}\big)
    \le C' d^2\beta^{-3/50}.
 \end{aligned}
$$
This proves (1), including the fields on which $p_0=0$ that
satisfy the event. There is no inverse at mass zero in (1).

## 3. Two powers from the same spectral projection

At $0<m\le1$ the inverse on $\Pi_t$ has norm at most $1/m$,
and on the complementary space at most $1/t$. Both spaces
reduce $D_m$ by normality. The estimate for the conjugate of
the first column, then for $C^{-1}$ times the second, gives
$$
 \boxed{\displaystyle
   |a v_1^T D_m^{-1} C^{-1}v_2|
       \le C d^4\left[\frac a m\,\beta^{-3/25}
                                     +a\beta^{1/10}\right].}        \tag{2}
$$
This includes columns on the same cell, distinct widths,
different origins and either of the two permitted runs.
The spin charge is moved onto the input, without commuting
it through the spectral projection. The left side is in the
original physical dimensions. On the whole gauge support it
is at most $d^4 a/m$. On the proposed window the bracket in
(2) is at most $C\beta^{-1/50}$ for all sufficiently large
cutoffs. In particular $(1+\log\beta)^4\beta^{-1/50}\to0$.

For the exact zero eigenspace alone the same calculation gives
the first term of (2). More generally one may take any
contraction on $\Pi_t$ between the two projected columns in
that term, with identical bounds. This will distinguish the
effect of changing a saturated propagator from changing the
normalization of the physical ensemble.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
