# A one-power matrix predictor sufficient for the unrestricted terminal gap

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-6 `/root`, 23 December 2026 UTC. Input main
**95d5cef9b21787d011cad349453794371848795e**.

## 1. Physical top law and predictor loss

Keep the original massless vacuum, full terminal coisometry, contacts, image
multiplicities, thermal spin structure and unrestricted gauge law of merged
#749.  At the actual source strength $t_b$ let $\mathcal A=\mathcal A_{t_b}$
be the actual terminal response contraction (1) of #749 and let

$$
                         g_*=\sigma_{\min}(\mathcal A)^2.
$$

All expectations below use this complete terminal-top law.  Let
$\mathcal F$ be physical gauge information and let $B$ be an
$\mathcal F$-measurable matrix predictor satisfying

$$
                         \|B\|_{\rm op}\le L,\qquad L\ge1.       \tag{1}
$$

Define the source-preserving one-power residual

$$
 R(B)=\mathbb E\|1-B\mathcal A\|_{\rm HS}^2.                    \tag{2}
$$

This is the trace of the matrix loss $\mathcal L(B)$ in
`overlap_terminal_prediction_dec16.md`; it uses one copy of the changing
density.  It is not a soft-probe norm and does not replace any source row.
Section 3 of that file already proves an event/predictor vacancy criterion.
The result below adds an explicit whole-law residual-to-gap probability and
the weighted discarded-mean identity.  Its $R(B)<1/4$ gate is a stronger
sufficient interface, not a replacement criterion or a new equivalence.

## 2. Residual-to-gap theorem

Fix $0<r<1$.  On the event

$$
                    \|1-B\mathcal A\|_{\rm op}\le r,
$$

every unit vector $v$ obeys

$$
 1\le\|(1-B\mathcal A)v\|+\|B\mathcal A v\|
   \le r+L\|\mathcal A v\|.
$$

Consequently

$$
                         g_*\ge{(1-r)^2\over L^2}.               \tag{3}
$$

Since operator norm is bounded by Hilbert--Schmidt norm, Markov's inequality
and (2) give the complete unrestricted probability bound

$$
 \boxed{\mathbb P\left\{g_*\ge{(1-r)^2\over L^2}\right\}
                 \ge1-{R(B)\over r^2}.}                         \tag{4}
$$

Thus any $r$ with $R(B)<r^2<1$ supplies the fixed positive threshold and
probability required by #749.  If $M$ is the fixed number of possible
Kramers representatives there, equations (4) and #749 (8) yield

$$
 \boxed{{\mathcal Z(t_b)\over Q(t_b)}
 \le {L^{2M}\over
       [1-R(B)/r^2](1-r)^{2M}}.}                                \tag{5}
$$

The convenient choice $r=1/2$ gives, whenever $R(B)<1/4$,

$$
 \boxed{\mathbb P\{g_*\ge1/(4L^2)\}\ge1-4R(B),\qquad
 {\mathcal Z(t_b)\over Q(t_b)}
 \le{(4L^2)^M\over1-4R(B)}.}                                   \tag{6}
$$

These constants are uniform in the fine cutoff at fixed terminal resolution.

## 3. Exact discarded-mean budget

Let $\mathcal F\subseteq\mathcal G$ be nested physical gauge information and
write

$$
 M_{\mathcal G}=\mathbb E(\mathcal A\mid\mathcal G),
 \qquad M_{\mathcal F}=\mathbb E(\mathcal A\mid\mathcal F).
$$

Because $B$ is $\mathcal F$-measurable, conditional Hilbert-space
orthogonality gives the exact three-part identity

$$
 \boxed{\begin{aligned}
 R(B)={}&\mathbb E\|B(\mathcal A-M_{\mathcal G})\|_{\rm HS}^2\\
 &+\mathbb E\|B(M_{\mathcal G}-M_{\mathcal F})\|_{\rm HS}^2\\
 &+\mathbb E\|1-BM_{\mathcal F}\|_{\rm HS}^2.
 \end{aligned}}                                                  \tag{7}
$$

The middle term is exactly the variance of the discarded conditional means,
with the same predictor weight.  In particular

$$
 R(B)\le L^2\mathbb E\|\mathcal A-M_{\mathcal G}\|_{\rm HS}^2
 +L^2\mathbb E\|M_{\mathcal G}-M_{\mathcal F}\|_{\rm HS}^2
 +\mathbb E\|1-BM_{\mathcal F}\|_{\rm HS}^2.                   \tag{8}
$$

No conditional mean has been silently dropped.  Equation (7) is the matrix
version of the scalar prediction decomposition in #735 and interfaces
directly with the one-power transport inequality of 16 December.

## 4. Loop-level supplier with bounded remainder

A one- or two-loop construction may choose a bounded inverse-like predictor
$B$ from $\mathcal F$.  To invoke (6), it is sufficient to prove in the same
physical top law that the sum of the three displayed terms in (7) is at most
$1/4-\epsilon$ for one fixed $\epsilon>0$.  The perturbative term must retain
the complete physical sources and chiral contacts.  A remainder estimate of
the form

$$
 R(B)\le R_{\rm loop}+C\beta^{-3/50},\qquad
 R_{\rm loop}\le1/4-2\epsilon                                  \tag{9}
$$

with fixed $C$ would imply (6) for sufficiently large $\beta$.  Equation
(9) may use the translated gain only if a separate source-preserving theorem
proves it for this exact residual and top law, including null sectors.  It is
an admissible interface, not a proved estimate here.  A remainder
that continues to obstruct the fixed margin after the translated gain must
carry at least $\beta^{3/50}$ cyclic growth at fixed relative strength.

The threshold also stress-tests all named obstructions.  If $\mathcal A$
has a zero singular direction, then
$\|1-B\mathcal A\|_{\rm op}\ge1$ for every bounded $B$; null saturation and
accidental kernels therefore contribute at least one to the fieldwise
squared residual and cannot be averaged away.  Thermal resonance is retained
through the same residual.  Charged sectors and every image multiplicity are
already part of $\mathcal A$ and its top law.

This theorem supplies a direct quantitative sufficient condition for the
gap probability of #749 and includes the discarded-mean variance exactly.
It does not prove $R(B)<1/4$ for any interacting predictor.  The extensive
clipped pressure error, a finite-volume calculation, a restricted topology
or #744's fine-mark comparison cannot establish (9).  No C14--C18
completion, trajectory, interacting limit, ledger or score change is
claimed.

Signed by OpenAI Codex GPT-6 `/root` under Li Botao.
