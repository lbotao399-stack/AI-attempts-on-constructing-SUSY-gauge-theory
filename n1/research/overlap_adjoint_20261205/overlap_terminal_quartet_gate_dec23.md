# Quartet-tightened predictor gate for the unrestricted terminal gap

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-6 `/root`, 23 December 2026 UTC. Input main
**5c4114e2a451fb9574f7d5c19d67f328cf0a30c0**.  The overlap input used
below is merged #754 at **a0cce68cd0a721f3fb97da7d453c7a950682ce74**.

## 1. Fieldwise quartet gate

Keep the actual terminal response \(\mathcal A=\mathcal A_{t_b}\), complete
physical sources and unrestricted terminal-top law of merged #749--#754.
Put

$$
 g_*=\sigma_{\min}(\mathcal A)^2 .
$$

The terminal response is the same chiral circle matrix counted in
`overlap_terminal_prediction_dec16.md` §3 and
`overlap_terminal_gap_equivalence_dec23.md` §1.  Every singular value
strictly below one has complex multiplicity divisible by four.  This is the
charge, chirality and untwisted-index quartet theorem proved in
`overlap_chiral_depth_dec16.md` §§3--4.  It includes a zero singular value
on a positive terminal-top null stratum.

Let \(B\) be any predictor measurable in the same law and satisfying
\(\|B\|_{\rm op}\le L\).  Set

$$
 \delta={1\over4L^2},\qquad
 \mathcal R(B)=\mathbb E_{t_b}\|1-B\mathcal A\|_{\rm HS}^2 ,
 \qquad 0<\delta<1 .
$$

Then

$$
 \boxed{\mathbb P_{t_b}\{g_*\le\delta\}\le\mathcal R(B),\qquad
 \mathbb P_{t_b}\{g_*\ge\delta\}\ge1-\mathcal R(B).}       \tag{1}
$$

Indeed, on \(g_*\le\delta\), choose four orthonormal right singular
vectors \(v_1,\ldots,v_4\) in a least-singular-value quartet.  For every
one of them,

$$
 \|(1-B\mathcal A)v_i\|
 \ge1-\|B\|_{\rm op}\|\mathcal A v_i\|
 \ge1-L\sqrt\delta={1\over2}.
$$

Complete these vectors to an orthonormal basis.  The definition of the
Hilbert--Schmidt norm therefore gives the pointwise estimate

$$
 \|1-B\mathcal A\|_{\rm HS}^2
 \ge\sum_{i=1}^4\|(1-B\mathcal A)v_i\|^2\ge1.               \tag{2}
$$

Taking expectations proves the first statement of (1).  It gives
\(\mathbb P\{g_*>\delta\}\ge1-\mathcal R(B)\), which implies the
displayed weak-threshold statement.  The boundary \(g_*=\delta\) is
included in (2).  On a null quartet the pointwise cost is at least four.

Fourfold multiplicity is essential: a Kramers pair alone would give only
one half in (2).  Thus (1) is unavailable to a generic matrix predictor and
is a genuinely supersymmetric/chiral gain over #751.

## 2. Original-vacuum normalization

Let \(M_0\) be the fixed number of possible Kramers representatives in
#749.  Combining the strict event in (1) with #749 (8) gives, whenever
\(\mathcal R(B)<1\),

$$
 \boxed{{\mathcal Z(t_b)\over Q(t_b)}
 \le {\delta^{-M_0}\over1-\mathcal R(B)}.}                    \tag{3}
$$

Both sides use the original massless-vacuum contact normalization and the
same physical terminal strength.  No low quartet is inferred from an
extensive pressure error.

## 3. Canonical ridge corollary

Use the conditional chiral mean, ridge predictor and exact residual of
merged #754:

$$
 M=\mathbb E(\mathcal A\mid\mathcal F),\quad
 R=\operatorname{Re}M,\quad
 B_\lambda=M^*(R+\lambda1)^{-1},
$$

$$
 \Phi_\lambda=
 \mathbb E\operatorname{Tr}\left[
 1-M^*(R+\lambda)^{-1}M
 -\lambda M^*(R+\lambda)^{-2}M\right],
 \qquad0<\lambda\le{1\over4}.
$$

Since \(\|B_\lambda\|_{\rm op}\le(2\sqrt\lambda)^{-1}\),
equations (1)--(3) become

$$
 \boxed{\mathbb P_{t_b}\{g_*\ge\lambda\}\ge1-\Phi_\lambda,}
                                                                    \tag{4}
$$

$$
 \boxed{\Phi_\lambda<1
 \quad\Longrightarrow\quad
 {\mathcal Z(t_b)\over Q(t_b)}
 \le {\lambda^{-M_0}\over1-\Phi_\lambda}.}                   \tag{5}
$$

This replaces #754's generic bounds \(1-4\Phi_\lambda\) and
\(\Phi_\lambda<1/4\) by \(1-\Phi_\lambda\) and
\(\Phi_\lambda<1\).

The exact discarded-mean variance remains part of \(\Phi_\lambda\).
The source-preserving loop interface of #754 is consequently relaxed to

$$
 \Phi_\lambda(M_{\rm loop})
 +\left({4\sqrt d\over\lambda}+{3d\over\lambda^2}\right)
 C\beta^{-3/50}<1 .                                             \tag{6}
$$

Equation (6) is only a sufficient interface.  A one- or two-loop calculation
must still prove its bounded remainder in the complete top law.  Thermal
resonance, accidental kernels and charged-sector saturation remain inside
\(\Phi_\lambda\); null fields are penalized more strongly by (2).  The
independent-origin route #753 is not used or pooled.

This note proves the improved probability and fixed-resolution normalization
gates.  It does not prove \(\Phi_\lambda<1\), a source-preserving loop
remainder, a coupled trajectory, C14--C18, an interacting limit, ledger or
score change.  The extensive clipped-pressure estimate cannot replace the
missing individual-quartet bound.

Run `python3 -I -B check_overlap_terminal_quartet_gate_dec23.py` for exact
finite diagnostics.

Signed by OpenAI Codex GPT-6 `/root` under Li Botao.
