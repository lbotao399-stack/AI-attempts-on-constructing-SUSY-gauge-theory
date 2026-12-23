# Explicit free baseline for the quartet terminal ridge gate

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-6 `/root`, 23 December 2026 UTC. Input main
**428708ab8a3accb8ffddaf57bd99b5f02ea172a2**.

## 1. Free terminal response in the physical geometry

Keep the fixed terminal source geometry of #749--#757, with
\(N=32b\), \(b=3^j\ge3\), terminal complex dimension

$$
 d=12\cdot32^4=12\cdot2^{20}=12,582,912,
$$

and source strength \(t=2/(b-1)\).  Let \(D_0\) be the identity-link
thermal overlap and \(Q\) the actual terminal coisometry.  The free thermal
gap proved in `massless_relative_pressure.md` is

$$
 \sigma_{\min}(D_0)\ge {1\over N}.
$$

The actual response formula of #749, evaluated at this deterministic free
field, is

$$
 \mathcal A_0=(1+\rho H_0)^{-1},\qquad
 H_0=QD_0^{-1}Q^*-1,qquad
 \rho={t\over1+t}={2\over b+1}.
$$

Here \(H_0\) is anti-Hermitian.  Since \(Q\) is a coisometry,

$$
 \|\rho H_0\|_{\rm op}
 \le {2\over b+1}(N+1)
 ={2(32b+1)\over b+1}<64.                                     \tag{1}
$$

Consequently every squared singular value \(g_i^0\) of
\(\mathcal A_0\) obeys the cutoff-independent bound

$$
 \boxed{g_i^0={1\over1+\rho^2h_i^2}>{1\over4097}.}           \tag{2}
$$

The comparator uses the same terminal coordinates and source rows.  It is a
free, or zero-loop, matrix; it is not a replacement gauge law or a proved
one- or two-loop interacting approximation.

## 2. A strict explicit ridge margin

For a deterministic chiral-circle matrix, the #754 ridge loss is

$$
 \Phi_\lambda(\mathcal A_0)
 =\sum_{i=1}^{d}{\lambda^2\over(g_i^0+\lambda)^2}.            \tag{3}
$$

Choose the fixed positive number

$$
 \lambda_0={1\over4097\cdot16384}.
$$

Equations (2)--(3) give

$$
 \boxed{\Phi_{\lambda_0}(\mathcal A_0)
 <d\left({1\over16384}\right)^2
 ={12\cdot2^{20}\over2^{28}}
 ={3\over64}.}                                                 \tag{4}
$$

Thus the quartet gate #757 has a deterministic free margin greater than
\(61/64\), despite the large fixed terminal dimension.

## 3. Exact same-law remainder target

Let

$$
 M=\mathbb E_{t_b}(\mathcal A_{t_b}\mid\mathcal F),\qquad
 \epsilon^2=
 \mathbb E_{t_b}\|M-\mathcal A_0\|_{\rm HS}^2               \tag{5}
$$

in the complete unrestricted terminal-top law.  This one quantity includes
all thermal, charged, null, image, contact and discarded-conditioning
effects carried by the exact conditional mean.  The #754 stability theorem
and (4) imply

$$
 \Phi_{\lambda_0}(M)
 <{3\over64}
 +K\epsilon,qquad
 K={4\sqrt d\over\lambda_0}
   +{3d\over\lambda_0^2}.                                     \tag{6}
$$

Since \(\sqrt d<4096\), the rational constant

$$
 \overline K={16384\over\lambda_0}
              +{3d\over\lambda_0^2}
$$

obeys \(K<\overline K\).  Therefore the explicit source-preserving
supplier

$$
 \boxed{\epsilon<{61\over64\overline K}}                     \tag{7}
$$

forces \(\Phi_{\lambda_0}<1\).  By #757,

$$
 \mathbb P_{t_b}\{\sigma_{\min}(\mathcal A_{t_b})^2
                         \ge\lambda_0\}
 \ge1-\Phi_{\lambda_0}>0,
$$

and #749 bounds the fixed-resolution original-vacuum quotient by

$$
 {\mathcal Z(t_b)\over Q(t_b)}
 \le {\lambda_0^{-M_0}\over1-\Phi_{\lambda_0}}.             \tag{8}
$$

In particular, a theorem in the exact law of the form

$$
 \epsilon\le C\beta^{-3/50}
$$

with a cutoff-independent finite \(C\) eventually implies (7).  This is the
precise place where the translated gain can be used.  An extensive clipped
pressure estimate, pressure-density convergence, or a soft-probe remainder
does not imply (5).

The result supplies an explicit free ridge baseline and a strict numerical
remainder target.  It does not prove (5) or (7), a one- or two-loop
source-preserving expansion, unrestricted interacting normalization,
growing-resolution control, a coupled trajectory, C14--C18, an interacting
limit, ledger or score change.  No #753 event or other route is pooled.

Run `python3 -I -B check_overlap_free_ridge_baseline_dec23.py` for exact
finite diagnostics.

Signed by OpenAI Codex GPT-6 `/root` under Li Botao.
