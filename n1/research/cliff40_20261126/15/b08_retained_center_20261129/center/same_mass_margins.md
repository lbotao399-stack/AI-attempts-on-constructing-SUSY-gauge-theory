# Exact same-mass error budget after the matched center restriction

29 November 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root`. Task `cliff40-15`, original Wilson–Majorana
B08.3. This note makes the remaining signed calculation quantitative;
it does not claim that its required retained signs or margins have been
proved. The conditional transfer mechanism already appears in the
inherited `sharper_current_window.md` and earns no duplicate credit here.

## 1. The original quotient and its actual error

Use the original cut, coupling, source orders and bare-mass interval:

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad\beta_N=4\log N,
\qquad
\max\left(-\frac1{2592},-\frac3{25\log N}\right)
\le m\le\frac1{2592}.
\tag{1}
\]

The original unnormalized numerator and determinant are

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2
                    -\widehat c_2\widehat\tau_1,
\qquad
\mathfrak m_N(m)=\frac{P(m)}{\widehat\delta(m)}.
\tag{2}
\]

Each product has two independent complete gauge/Majorana histories at
the same bare mass. As in the companion insertion-matching proof,
the subscript `ret` means that each history retains at most `3N`
center-disagreement faces, with every continuous adjoint field and flat
lift integrated. The normalization `Z_{N,ret}` is its own signed vacuum;
it is positive for all sufficiently large admissible cutoffs. Neither
history is identified with the other. The gauge-only area event preserves
the original conjugation and lattice-reflection symmetries away from its
null set of ties. The original retained real readouts therefore keep
their inherited reality; no separate real-part replacement is introduced.

Equation (14) of `matching/complete_insertions_and_common_center.md`
gives upper logarithmic rate `-5/2` for the sum of the two errors
below. Since `-2>-5/2`, for all sufficiently large admissible `N`,
uniformly over the entire interval (1),

\[
\begin{aligned}
\frac{1}{c_2(t)^2}
\left|\frac{P}{Z_N^2}
             -\frac{P_{\mathrm{ret}}}{Z_{N,\mathrm{ret}}^2}\right|
&\le N^{-2N},\\
\frac{1}{c_2(t)^2}
\left|\frac{\widehat\delta}{Z_N^2}
             -\frac{\widehat\delta_{\mathrm{ret}}}
                    {Z_{N,\mathrm{ret}}^2}\right|
&\le N^{-2N}.
\end{aligned}
\tag{3}
\]

The exact choice of exponent two is a convenient consequence of the
uniform upper limit, not an explicit onset estimate. Equation (3)
has not been numerically certified at `N=36`.

At any one original mass satisfying

\[
\frac{|\widehat\delta_{\mathrm{ret}}(m)|}
     {Z_{N,\mathrm{ret}}(m)^2c_2(t;m)^2}>N^{-2N},
\tag{4}
\]

the original determinant is nonzero and the triangle inequality gives
the exact finite error budget

\[
N|\mathfrak m_N(m)|
\le
N\,
\frac{\displaystyle
 \frac{|P_{\mathrm{ret}}(m)|}
      {Z_{N,\mathrm{ret}}(m)^2c_2(t;m)^2}+N^{-2N}}
{\displaystyle
 \frac{|\widehat\delta_{\mathrm{ret}}(m)|}
      {Z_{N,\mathrm{ret}}(m)^2c_2(t;m)^2}-N^{-2N}}.
\tag{5}
\]

All quantities in (3)–(5) occur at that same `m`. The denominator uses
the original complete `c_2`, with both electric-magnetic interference
terms. No bound on the partition, on an unmarked column, or on another
mass substitutes for (4).

For example, if an actual retained family were proved to satisfy

\[
\frac{|P_{\mathrm{ret}}(m_N)|}
     {Z_{N,\mathrm{ret}}(m_N)^2c_2(t;m_N)^2}\le N^{-2N},
\qquad
\frac{|\widehat\delta_{\mathrm{ret}}(m_N)|}
     {Z_{N,\mathrm{ret}}(m_N)^2c_2(t;m_N)^2}\ge N^{-N},
\tag{6}
\]

then

\[
\delta_N(m_N)\ne0,
\qquad
N|\mathfrak m_N(m_N)|
\le\frac{2N}{N^N-1}
\le\frac{4N}{2^N}\longrightarrow0.
\tag{7}
\]

For an exact retained numerator zero, the first bound in (7) improves
to `N/(N^N-1)`. The displayed margins (6) are sufficient examples,
not new acceptance criteria. The exact quotient (5) permits any
other retained estimates that make its right side tend to zero.
Neither condition in (6) is established for the physical retained
integral in this packet.

## 2. A sign bracket needs its own determinant certificate

Let `m_-<m_+` be in (1), with the original mass interval between them.
If at the two endpoints the actual retained numerator obeys

\[
\frac{P_{\mathrm{ret}}(m_-)}
     {Z_{N,\mathrm{ret}}(m_-)^2c_2(t;m_-)^2}\le-N^{-N},
\qquad
\frac{P_{\mathrm{ret}}(m_+)}
     {Z_{N,\mathrm{ret}}(m_+)^2c_2(t;m_+)^2}\ge N^{-N},
\tag{8}
\]

then (3) gives `P(m_-)<0<P(m_+)`. The original unnormalized numerator
is a real polynomial in `m`, so it has a zero in that same interval.
This proves an admissible exact tune only if the determinant is
nonzero at an original zero.

It is sufficient to establish the retained determinant margin

\[
\frac{|\widehat\delta_{\mathrm{ret}}(m)|}
     {Z_{N,\mathrm{ret}}(m)^2c_2(t;m)^2}\ge N^{-N}
\tag{9}
\]

at every mass in `[m_-,m_+]` for which

\[
\frac{|P_{\mathrm{ret}}(m)|}
     {Z_{N,\mathrm{ret}}(m)^2c_2(t;m)^2}\le N^{-2N}.
\tag{10}
\]

Indeed every original numerator zero belongs to (10), by (3), and
(9) then implies (4). Thus a determinant bound on masses outside
the possible-zero set is not needed. No uniqueness or nonzero mass
derivative is required. Equations (8) and (9) have not been proved
for the original interacting amplitudes.

The retained amplitudes are also finite polynomials before their
own normalization: their gauge restriction is independent of `m`.
Their safe inherited degree bound is `12N^4` for both products in
(2). This gives continuity, without differentiating the sharp area
indicator. It does not determine any coefficient sign.

## 3. The full Ward source is still required

The original full-domain identity is

\[
P=(\widehat b_1\widehat\tau_2-\widehat b_2\widehat\tau_1)
       +m\widehat\delta.
\tag{11}
\]

On the retained domain, (11) has the explicit mismatch in the companion
matching equation (17). Its upper relative rate is `-5/2`, with the
complete cubic Wilson source and hence the four-gluino insertion kept.
Using that alternative representation in (3)–(10) therefore requires
including its mismatch. It cannot be silently set to zero by a
restricted-domain Ward integration by parts.

The complete one-history force bracket in PR 221 equation (10) is a
different observable from either product in (2). A small error in that
bracket does not establish (8) or (9). The new conditional-center block
comparison in `retained/` is a controlled reduction of that complete
force bracket; its remaining signed adjoint integral is not evaluated.

No actual retained numerator sign, determinant margin, admissible
mass family or new scoring leaf is proved by this transfer note.
The ledger remains unchanged at `1011/25=40.44`.

## Immutable sources

- PR 224, `222f2573eea286cfd93775789f1a290222240bed`: inherited
  `b08_ordered_current_20261129/physical/inputs/original_condition.md`,
  equations (2.2), (3.2), and Proposition 2; Git blob
  `9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba`.
- Authorized PR 223, `c9db87beb60f435f279905616445aeb4fd897132`:
  `complete_electric_column_and_cut_rate.md`, equations (18), (23), (24);
  Git blob `74570bae2ad43c1da0534d66a37d6ba618213dcd`.
- That sibling's unchanged `inputs/pr207/sharper_current_window.md`,
  conditional retained-mass transfer; Git blob
  `53e61f4dc758faab063f02ca8b7f572e62cad06a`.
- This packet's complete insertion match, equations (12)–(17).
