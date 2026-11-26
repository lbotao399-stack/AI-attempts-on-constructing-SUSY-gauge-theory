# B08: a full interacting current inequality and exact mass response

26 November 2026, America/Los_Angeles. Human operator: Li Botao
(`lbotao399-stack`). Actual AI system: ChatGPT, GPT-6 Astra Pro,
coordinating `/root` with the separately tasked authors and reviewers
`b08_determinant_signal`, `b08_connected_saturation`, and
`b08_reference_response`. Issue149 / `cliff40-15`, original
Wilson--Majorana B08, continuing Issue104 and PR166. The original
Ward condition retains its PR75 Claude Code attribution.

- Inspected main: `96ed5dd0ef900f1f511f68ef41460427bc97c39f`.
- Parent scientific packet: `13bd685f11823b3534cf227c9ef3a64328178e82`.
- Bounded output: `n1/research/cliff40_20261126/15/b08_signal/`.
- Frozen acceptance: `b1ad828db63243a62941cc7416fe970710ffc654`.
- First missing estimate: the complete interacting current determinant
  and relative response at its physical signal scale after both independent
  coarse integrations, with endpoint and trajectory-domain control.

**B08 remains open. The accepted Wilson score remains 40.**
The new interacting result is a nonnegative discrete Wronskian for the
original complete current, together with exact equality cases. It gives
a direct identity relating the determinant to the original supersymmetry
defect. The other two components quantify the complete Gaussian third
mass response and every reference-current mass derivative, including an
exact cancellation of the nearest current poles in the Ward ratio.

## Three proved results and their domains

| Result | Exact new statement | Scope |
|---|---|---|
| [Full-current discrete Wronskian](determinant/physical_current_discrete_wronskian.md) | `c1 partial c1 - c2 partial c2 >= 0`, with complete positive spectral decomposition, equality cases, and the exact Ward-zero and current-mixing identities below. | The actual interacting physical law for every positive bare beta in the transfer interval. All electric and magnetic clover leaves, original spinors, colors, thermal images and integrations remain. Uniform strictness and a determinant margin are not supplied. |
| [Third complete Gaussian mass response](saturation/third_mass_response.md) | The full retained Gaussian third derivative has an explicit harmonic-sum upper bound and a logarithmically divergent lower bound. Odd-current cuts admit one covariance line. | The complete identity reference at retained radius two, throughout the signed mass cap. No divergence of the physical Ward ratio is inferred. The uniform first-two-real-derivative route remains available. |
| [Complete reference mass derivatives](reference/reference_mass_jets.md) | Summable mass coefficients at radius `1/(4N)` retain the original `N^-4`, `N^-5`, `N^-9` signal scales. The full Ward ratio has exact removable values at the nearest individual-current poles. | The complete fixed-period compact weak-coupling reference, with the original full flat-holonomy residue. This is not a uniform interacting comparison along the prescribed coupling sequence. |

## 1. A positive physical combination after the full integration

Use the original `chi=chi^E+chi^B`, `T_0`, `S_0`, `c_i`, `tau_i`, `s_i`
and `b_i`; these are exactly the original B08 readouts. The domain is
`beta=4/g^2>0`, `|m|<=1/2592` and the original hopping interval
`0<kappa=1/[2(m+4)]<1/6`. At `t=N/3` the theorem applies for `3|N`,
`N>=12`. Its more general separated domain is `4<=t<N/2`.

The complete coherent adjoint, including the sign of every reflected
electric leaf, obeys

\[
                 \Theta\chi=-C\gamma_0\chi.
\]

The proof retains the physical canonical normalization and derives the
odd-source trace sign directly from the full graded order. It does not
infer the original readout from positivity of an unrelated source Gram
matrix. Folding the complete physical transfer spectrum, with both
thermal images, gives

\[
 \boxed{\displaystyle
 c_1\partial_0^c c_1-c_2\partial_0^c c_2\ge0.}
\]

The centered difference has its exact spectral factor `sinh(E)`. The
proof supplies the full pairwise positive expansion, not a replacement
by a continuum derivative. Equality occurs precisely when the full
current occupies only zero absolute transition energy, or only one
positive absolute transition energy with a saturated folded spinor
cone and no zero-energy contribution. At least two distinct occupied
absolute energies, or an unsaturated cone at a positive energy, give
strict positivity. These exceptional physical configurations have not
yet been excluded uniformly on the required trajectory.

The original point probe and spatially summed sink remain. Each
quadratic amplitude product is a product of two independently completed
physical integrals. Exact blocking of each factor preserves this result;
no conditional determinant at a single coarse field replaces it.

## 2. The exact determinant--defect relation

The original current and Ward identities are

\[
 S_0=\gamma_0\chi-2T_0,\qquad
 s_1=\partial_0^c c_2-2\tau_1,\qquad
 s_2=\partial_0^c c_1-2\tau_2,
 \qquad s_i+b_i+mc_i=0.
\]

Their complete algebra gives

\[
\boxed{\begin{aligned}
2(c_1\tau_2-c_2\tau_1)
 &=c_1\partial_0^c c_1-c_2\partial_0^c c_2-c_1s_2+c_2s_1\\
 &=c_1\partial_0^c c_1-c_2\partial_0^c c_2+c_1b_2-c_2b_1.
\end{aligned}}
\]

The bare-mass terms cancel identically. The same complete physical
quantity therefore connects determinant control with control of the
supersymmetry-breaking defect. In particular, the needed comparison is
of `c1 b2-c2 b1` against the displayed spectral signal. The earlier
admission of `B_0`, including its point-split cubic, does not yet supply
that comparison after physical saturation and both coarse integrations.

If the original two Ward equations are established with an independently
controlled mixing coefficient,

\[
 s_i+A\tau_i+\mathfrak m c_i=0,
\]

then the exact relation is

\[
 \boxed{(2-A)(c_1\tau_2-c_2\tau_1)
             =c_1\partial_0^c c_1-c_2\partial_0^c c_2.}
\]

For example, `|A|<=1` and strict positivity of the right side imply

\[
\frac{c_1\partial_0^c c_1-c_2\partial_0^c c_2}{3}
\le c_1\tau_2-c_2\tau_1
\le c_1\partial_0^c c_1-c_2\partial_0^c c_2.
\]

This is a conditional consequence, not an independently proved mixing
bound. Defining `A` by dividing by the unknown determinant and then
using the identity to assert nonvanishing would be circular. Residual
Ward terms cannot be discarded.

There is a second exact reduction at a zero of the original numerator.
If the Wronskian is strict and `s2 tau1-s1 tau2=0`, then

\[
\left|c_1\tau_2-c_2\tau_1\right|
=\frac{(c_1\partial_0^c c_1-c_2\partial_0^c c_2)
          \sqrt{|\tau_1|^2+|\tau_2|^2}}
        {\sqrt{|\partial_0^c c_1|^2+|\partial_0^c c_2|^2}}.
\]

Thus a common numerator/denominator zero in the strict case forces
`tau1=tau2=0`. A uniform lower bound for that electric-response pair
is not inferred from a positive electric contact. The existing complete
auxiliary thermal counterexample remains consistent: its determinant
vanishes away from a Ward-numerator zero while this Wronskian is strict.

## 3. The exact mass price of complete Berezin saturation

Here `N` is the fine period, the retained period is `N/3`, and
`mathcal G_m` is the already defined complete normalized retained
Gaussian map. Every retained generator, all eighty-one aliases, and all
source degrees remain. On the original real signed mass interval,

\[
 \left\|\partial_m^3\mathcal G_m\right\|_{2,\rho\to\rho}
 \le20\sum_{k=1}^{\lceil N/6\rceil}\frac1k+60.
\]

The same bound holds for any finite number of complete independent
replicas. At zero mass, for `3|N` and `N>=128`,

\[
 \left\|\left.\partial_m^3\mathcal G_m\right|_{m=0}
                    \right\|_{2,\rho\to\rho}
 \ge\frac{\lfloor\log_2(N/128)\rfloor+1}{16\pi^4}
                                      -\frac{135}{32}.
\]

This lower bound can be negative at moderate periods. Its logarithmic
growth is proved using the full local twelve-coordinate mass insertion,
complete Fourier aliases and a global bound for every omitted positive
contribution's possible negative trace part. It is not inferred from
finite numerical samples.

The already proved first and second Gaussian response bounds `9/8` and
`201/32` remain uniform. The third bound rules out propagating an unchanged
uniform bound on every mass derivative, but does not obstruct B08's first
physical mass derivative or a comparison using the second real derivative.
In a complete Wick graph, a cut separating two original odd currents has
odd crossing parity and permits one covariance line. The source-free
two-line parity argument therefore does not remove this physical long
line. No new physical-partition lower-bound prerequisite is imposed.

## 4. Reference responses at their full physical signal scales

For the original compact reference, `3|N`, `N>=9`, `t=N/3`, and
`|m|<=1/2592`, the new complete coefficient bounds include

\[
 N^4\sum_{n=0}^{\infty}
 \frac{|\partial_m^n c_{i,0}(m)|}{n!(4N)^n}
 \le4\cdot10^9e^{-N|\log(1+m)|/6},
\]

\[
 N^5\sum_{n=0}^{\infty}
 \frac{|\partial_m^n\tau_{i,0}(m)|}{n!(4N)^n}
 \le3\cdot10^{14}[1+N|\log(1+m)|]e^{-N|\log(1+m)|/6},
\]

with the same latter bound for `s_{i,0}`, and

\[
 N^9\sum_{n=0}^{\infty}
 \frac{|\partial_m^n\delta_{N,0}(m)|}{n!(4N)^n}
 \le3\cdot10^{24}[1+N|\log(1+m)|]e^{-N|\log(1+m)|/3}.
\]

The proof retains the temporal contact terms at `0,1,N-1` in every mass
convolution. Combined with the prior explicit positive reference margin,
these estimates give a stated uniform relative determinant response on
every bounded `N|m|` interval. They do not control the compensated
interacting current error at that scale.

The nearest individual-current mass poles can also be evaluated exactly:

\[
 \operatorname*{Res}_{m=e^{i\pi/N}-1}c_{2,0}(m)
                    =-\frac{18i\sqrt3}{N^5},
\]

\[
 \lim_{m\to e^{i\pi/N}-1}
 (m-e^{i\pi/N}+1)^2\delta_{N,0}(m)
              =\frac{144\sqrt3\sin(\pi/N)}{N^{10}}\ne0.
\]

All nonzero spatial modes are analytic at these points. The complete
Ward ratio therefore has removable singularities with values

\[
 \boxed{\mathfrak m_{N,0}(e^{i\pi/N}-1)=i\sin(\pi/N),\qquad
 \mathfrak m_{N,0}(e^{-i\pi/N}-1)=-i\sin(\pi/N).}
\]

The compact harmonic term is essential to the nonzero determinant double
coefficient. Individual-current poles are not a Ward-ratio obstruction.
No exchange of the fixed-period compact weak-coupling limit with the
interacting logarithmic sequence is made. PR81's earlier ordered roots
and C1 limit and PR163's earlier fixed-period root are prior results.

## Verification and remaining work

Run from this packet:

```sh
python3 -I -B reproduce.py --check
```

Each component includes its exact verifier, certificate and immutable
source registry. Every component receives a separately attributed internal
AI review. The finite Clifford, source, Fourier, graph and thermal checks
support the written proof; they do not certify unproved trajectory
uniformity. Review authorship and shared earlier inputs are disclosed.
No new proof-assistant declaration is claimed.

The next interacting estimate can use the exact defect identity above:
control its signed defect combination relative to a strict physical
Wronskian, with the required mass and coupling responses. The alternative
Ward-zero identity needs strictness and a physical electric-response
margin. Neither route is supplied by the present upper bounds alone.

Original RC keeps `g_N^2=K_0/log N` fixed as the bare prescription. For
the distinct fixed-output RC', the required derivative remains

\[
 \left.\frac{d\mathfrak m}{dm}\right|_{\beta_0=\bar\beta}
 =\partial_m\mathfrak m
 -\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
                                      \partial_\beta\mathfrak m,
\]

after the actual output coordinate and its nonzero denominator have been
established. No full C15 prerequisite is added to a sufficient direct
B08 argument. The interacting determinant margin, endpoint signs,
physical slope and required trajectory-domain bounds remain open.
The common physical partition cancels. No criterion, score, ownership
or inherited proof is changed by this packet.
