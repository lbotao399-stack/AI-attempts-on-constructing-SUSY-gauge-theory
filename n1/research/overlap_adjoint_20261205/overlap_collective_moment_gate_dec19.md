# Determinant-weighted Weyl and collar moments for the collective gate

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, 19 December
2026, continuing merged PR #654.

**Status.** The collective terminal estimate of #654 reduces its strongest
neutral fixed-cluster branch to two global moment tests.  This note gives a
determinant-weighted sufficient physical-law condition for the spectral
test, a single-face sufficient condition for the collar test, and sharp fixtures showing that
the presently proved pure-gauge count and first collar moment do not imply
either supplier.  The suppliers themselves remain unproved under the full
physical law.  No unrestricted normalization theorem, C14--C18 gate,
continuum limit, ledger edit or score is claimed.

## 1. The physical spectral statistic

Use the original zero-mass adjoint half-overlap vacuum law

\[
 d\mathbb P_0=Z_0^{-1}p_0\,d\mu_\beta
\tag{1}
\]

with periodic gauge links and spatial spin boundary conditions, and
antiperiodic temporal spin boundary conditions.
Let

\[
 G=2N\,\mathrm {chir}\,D,\qquad
 J=(1+G^2)^{-1/2},\qquad V=N^4.                           \tag{2}
\]

For each field define the complete counting function

\[
 \mathcal N_G(t)=\operatorname {Tr}1_{\{|G|\le t\}},
 \qquad t\ge0,                                           \tag{3}
\]

including every complex spin-color slot, exact or accidental kernel,
charged copy and image multiplicity.  The trace in #654's moment test has
the exact layer-cake representation

\[
 \boxed{\quad
 \operatorname {Tr}J^4
 =\int_0^\infty {4t\over(1+t^2)^3}\,\mathcal N_G(t)\,dt.
 \quad}                                                   \tag{4}
\]

Indeed for every nonnegative singular value `lambda`,

\[
 \int_\lambda^\infty {4t\over(1+t^2)^3}\,dt
 ={1\over(1+\lambda^2)^2}.                               \tag{5}
\]

Equation (4) uses one power of the original physical vacuum density.  It is
not a soft spectral probe or a second gauge law.

## 2. A determinant-weighted Weyl supplier

Suppose that for constants independent of the cutoff,

\[
 \boxed{\qquad
 E_0\mathcal N_G(t)\le C_0(1+t^4)
 \quad(0\le t\le N).
 \qquad}                                                  \tag{6}
\]

The full terminal space has at most `12V` complex slots.  Splitting (4) at
one and `N`, using

\[
 {4t\over(1+t^2)^3}\le4t\quad(0\le t\le1),\qquad
 {4t\over(1+t^2)^3}\le4t^{-5}\quad(t\ge1),              \tag{7}
\]

gives the explicit bound

\[
 \boxed{\quad
 E_0\operatorname {Tr}J^4
 \le4C_0+8C_0\log N+12.
 \quad}                                                   \tag{8}
\]

The last constant follows from

\[
 12V\int_N^\infty {4t\over(1+t^2)^3}\,dt
 ={12N^4\over(1+N^2)^2}\le12.                            \tag{9}
\]

Consequently for every fixed `eta>0`,

\[
 \mathbb P_0\{\operatorname {Tr}J^4>N^\eta\}
 \le {4C_0+8C_0\log N+12\over N^\eta}\longrightarrow0. \tag{10}
\]

Thus (6) supplies the first global event in (4) of
`overlap_collective_terminal_dec19.md` for every `0<eta<1/2`.
It does not control an ordered source word on the exceptional event.

## 3. Why the current spectral count is insufficient

The high-probability plane estimate currently has the form

\[
 \#\{\sigma(D)\le s\}
 \le C V(s^4+q^4),\qquad
 q={\ell^5\over\sqrt\beta},\quad \ell=1+\log\beta.       \tag{11}
\]

After the scaling in (2), it gives only

\[
 \mathcal N_G(t)\le C\bigl(t^4+Vq^4\bigr),qquad
 Vq^4={N^4\ell^{20}\over\beta^2}.                       \tag{12}
\]

Inserting (12) in (4) leaves an additive cost of order `Vq^4`,
which is larger than every `N^eta` with `eta<1/2` on
`beta/log N` in a fixed positive compact interval.

This is not merely a weakness of the integration.  For any integer
`M<=min{C Vq^4,12V}`, take `M` positive singular values arbitrarily close to zero
and place all remaining values above `N`.  The count (12) holds after a
fixed adjustment of `C`, while

\[
 \operatorname {Tr}J^4\longrightarrow M.                \tag{13}
\]

The fixture may use positive values, so it does not rely on a vacuum-null
exact kernel.  It proves that the additive `Vq^4` term must be removed or
replaced by determinant-weighted information; the pure-gauge count alone
cannot imply (8).

## 4. The single-face collar supplier

Let `s_f` be the positive collar margin of #654.  Translation invariance of
the physical vacuum shows that the second moment test there follows from the
single-face estimate

\[
 \boxed{\qquad
 E_0[s_f^{-8}]\le C_c(1+\log N)^a
 \qquad}                                                  \tag{14}
\]

for one fixed face and fixed constants.  Indeed

\[
 E_0\left[{1\over V}\sum_f s_f^{-8}\right]
 \le C'_c(1+\log N)^a,                                   \tag{15}
\]

where the fixed factor counts face orientations, and hence

\[
 \mathbb P_0\left\{{1\over V}\sum_f s_f^{-8}>N^\eta\right\}
 \le {C'_c(1+\log N)^a\over N^\eta}\longrightarrow0.    \tag{16}
\]

Again this proves only the probability of the global moment event, not an
absolute bound for every source coefficient on its complement.

The first moment proved in #654,

\[
 \sup_{N,f}E_0[s_f^{-1}]<\infty,                         \tag{17}
\]

does not imply (14).  A translation-invariant algebraic fixture makes this
sharp.  With `F` faces, choose one face uniformly, put `s^{-1}=F` there and
`s^{-1}=1` elsewhere.  Then every face has expectation below two and

\[
 {1\over F}\sum_f s_f^{-8}=F^7+1-F^{-1}.                \tag{18}
\]

Moreover `sum_f s_f^{-1}=2F-1` deterministically, so even a global bound

\[
 E\exp\!\left(c\sum_f s_f^{-1}\right)\le e^{C F}         \tag{19}
\]

is compatible with (18).  A genuinely local tail or higher single-face
moment is required.

## 5. Interface and remaining physical estimates

Equations (6) and (14), if proved in the original physical vacuum, make both
global tests of #654 overwhelmingly probable for any fixed
`0<eta<1/2`.  They retain thermal resonance, accidental kernels, charged
sectors and all images through (3), and retain the original collar through
(14).  They do not supply the separated spectral window, charged two-plane
test, source-weighted exceptional-set bound or actual coupled trajectory.

The precise next analytic targets are therefore:

1. remove the additive `Vq^4` term from the low-mode count after weighting
   by the single Majorana vacuum density, proving (6) or an integrated
   version strong enough for (8);
2. prove a local collar tail under the same physical density strong enough
   for (14), rather than only a global extensive exponential price.

The extensive clipped-pressure error does not imply either target.  A
persistent noncontact contribution at fixed relative strength still needs
at least `beta^(3/50)` cyclic growth to defeat the translated
`beta^(-3/50)` gain.  No topology component, charge sector, source,
terminal image or research route is pooled.  Open research PR #600 and
scoring PR #603 are untouched.

This target is distinct from open PR #600's conditional one-variable
`W2` route: at `k=1`, that estimate rescales only to an
`N^2 t^2`-type count and does not prove the cutoff-uniform `1+t^4`
bound (6).

## 6. Reproduction

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_collective_moment_gate_dec19.py
```

The checker verifies the layer-cake identity, the three-range constants,
Markov transfers, the scaled count obstruction, positive near-kernel
fixtures, and the translation-invariant collar counterexample.  These are
finite algebraic checks, not an interacting gauge quadrature.

