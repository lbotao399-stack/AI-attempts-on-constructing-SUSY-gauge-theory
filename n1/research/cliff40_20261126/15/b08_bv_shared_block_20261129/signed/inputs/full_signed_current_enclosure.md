# Complete signed physical current enclosure at the original cut

29 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/joint_physical_34.
Issue 149, cliff40-15. Immutable scientific input: PR 215,
3734fd7bf60dbc9dc1726117697a5f45b7d5882e.

This note specializes the adjacent joint temporal kernel theorem to the
original determinant and signed Ward numerator. It gives exact signed
centers and covariance errors relative to the complete separated-current
signal. None of these actual centers or errors is evaluated here.
Consequently no regular mass, endpoint sign, tuned family, or increment
from the reviewed 40.44 is claimed.

## 1. Complete columns and the unchanged parameters

Keep the original physical law, oriented Majorana Pfaffian, full spinor
index \(a\), clover leaves, thermal spin structure, source contacts, and
complete physical trace. Throughout,

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le\frac1{2592},\qquad
g_N^2=\frac1{\log N},\qquad \beta_N=4\log N.
\tag{1}
\]

Use the inherited complete normalized column notation
\([\Phi]_{t,\chi}\) from [4]. At each fixed mass and coupling use the
simultaneous half-power representative justified in the adjacent
[kernel theorem](../kernel/complete_joint_temporal_kernel.md).
For the width-two current and the width-eight source combinations this
means, with the original index \(a\) retained,

\[
\begin{aligned}
[\chi]_{t,\chi,a}
&=\frac{T^{(t-2)/2}T_{\chi_a}^{(2)}
             T^{(N-t-2)/2}}{\sqrt{N^3Z_Nc_2(t)}},\\
\left[\frac{\Phi(3)-\Phi(-3)}2\right]_{t,\chi,a}
&=\frac{
T^{(t-8)/2}
 (T^6T_{\Phi_a}^{(2)}-T_{\Phi_a}^{(2)}T^6)
 T^{(N-t-8)/2}}
 {2\sqrt{N^3Z_Nc_2(t)}}.
\end{aligned}
\tag{2}
\]

Here \(\Phi\) is one of the original \(\chi,\chi^E,\chi^B,S_0,T_0\).
The second line is the algebraic difference of that source at its
original slices \(+3,-3\) relative to its center. It defines no changed
physical derivative or new physical field. Padding a width-two mark
to width eight by \(T^3\) on each side leaves the first line unchanged.
All columns in every formula are transported together. In particular
one never conjugates the noncommuting differentiable integer factors
of [4] as though they were half powers, and no derivative of this
fixed-parameter change of representative is asserted.

The pairing is the inherited underlying real Hilbert pairing,

\[
\langle[\Phi],[\Psi]\rangle
=\operatorname{Re}\sum_a
 \operatorname{Tr}_{\rm physical}([\Phi]_a^\dagger[\Psi]_a).
\tag{3}
\]

Every real and imaginary operator coordinate and every spinor output
is retained. Tensor products below use two independent copies of this
complete real Hilbert space. The suppressed subscript on brackets is
always the original \(t,\chi\). The original strict current theorem
and source dictionary give

\[
\|[\chi]\|^2=\|\gamma_0[\chi]\|^2=1,\qquad
\langle[\chi],\gamma_0[\chi]\rangle=\frac{c_1}{c_2},
\qquad c_2>0,\qquad 1-\frac{c_1^2}{c_2^2}>0.
\tag{4}
\]

The strict second inequality in (4) can also be checked directly
from the inherited source adjoint. Equality in its two-column
Cauchy--Schwarz inequality would give
\(\gamma_0[\chi]=[\chi]\) or
\(\gamma_0[\chi]=-[\chi]\). Injectivity and dense range of the two
positive thermal weights transfer that equality to the complete
width-two current mark. The original coherent adjoint and
\(\gamma_0^*(-C\gamma_0)=-(-C\gamma_0)\gamma_0\)
then give its opposite eigenvalue after taking the adjoint. The
complete mark would vanish, contradicting \(c_2>0\).

The known positive denominator here is the complete original current
signal; no unmarked partition ratio or fixed-field minor replaces it.
For the smallest admitted period, \(N=36,t=12\), the width-eight
thermal powers in the unweighted trace are \(4,16\); the two half
powers in (2) are \(2,8\). Both unequal arcs stay positive for every
period in (1), including the odd admitted periods.

## 2. Full reconstruction and the mixed readout signs

The inherited exact temporal reconstruction [1] applies to every
complete source in (2):

\[
[\partial_0^c\Phi]
=\int_{\mathbb R}
 \frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
 T^{is}\left[\frac{\Phi(3)-\Phi(-3)}2\right]T^{-is}.
\tag{5}
\]

The left side uses exactly the original centered difference and
width-four commutator. For the original current readouts, all signs
are therefore fixed by the original complete source dictionary:

\[
\begin{aligned}
\frac{s_2}{c_2}
&=\int_{\mathbb R}
 \frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
 \left\langle[\chi],
 T^{is}\left[\frac{S_0(3)-S_0(-3)}2\right]T^{-is}\right\rangle,\\
\frac{s_1}{c_2}
&=\int_{\mathbb R}
 \frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
 \left\langle\gamma_0[\chi],
 T^{is}\left[\frac{S_0(3)-S_0(-3)}2\right]T^{-is}\right\rangle,\\
\frac{\tau_2}{c_2}
&=\int_{\mathbb R}
 \frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
 \left\langle[\chi],
 T^{is}\left[\frac{T_0(3)-T_0(-3)}2\right]T^{-is}\right\rangle,\\
\frac{\tau_1}{c_2}
&=\int_{\mathbb R}
 \frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
 \left\langle\gamma_0[\chi],
 T^{is}\left[\frac{T_0(3)-T_0(-3)}2\right]T^{-is}\right\rangle.
\end{aligned}
\tag{6}
\]

There is no inference of a mixed sign from the positive diagonal
moments. The unfiltered pairings are also exact original readouts:

\[
\begin{aligned}
\left\langle[\chi],
 \left[\frac{\Phi(3)-\Phi(-3)}2\right]\right\rangle
 &=\frac{\ell_2[
   \mathcal G^{\Phi,\chi}(t+3)-\mathcal G^{\Phi,\chi}(t-3)]}{2c_2(t)},\\
\left\langle\gamma_0[\chi],
 \left[\frac{\Phi(3)-\Phi(-3)}2\right]\right\rangle
 &=\frac{\ell_1[
   \mathcal G^{\Phi,\chi}(t+3)-\mathcal G^{\Phi,\chi}(t-3)]}{2c_2(t)},
 \qquad \Phi=S_0,T_0.
\end{aligned}
\tag{7}
\]

The \(\mathcal G^{\Phi,\Psi}\) notation, inherited from [2,3], means the
full spatially summed sink \(\Phi_t\) followed by the original probe
\(\Psi(0)\). The original \(\ell_1,\ell_2\) are kept with their complete
spinor traces.

## 3. All covariance entries are original two-current correlations

For each ordered pair \((\Phi,\Psi)\) with
\(\Phi,\Psi\in\{S_0,T_0\}\), expand both differences before any
translation. The four actual source placements are
\((t+3,3),(t+3,-3),(t-3,3),(t-3,-3)\), with signs \(+,-,-,+\).
Translation preserves the order of the two odd sources and retains
the original antiperiodic continuation at the slice \(-3\). Thus

\[
\begin{aligned}
&\mathcal G^{(\Phi(3)-\Phi(-3))/2,\,
                    (\Psi(3)-\Psi(-3))/2}(t)\\
&=\frac14\left[
 \mathcal G^{\Phi,\Psi}(t)
-\mathcal G^{\Phi,\Psi}(t+6)
-\mathcal G^{\Phi,\Psi}(t-6)
+\mathcal G^{\Phi,\Psi}(t)\right].
\end{aligned}
\tag{8}
\]

The bare \(S_0,T_0\) have the opposite coherent adjoint sign to
\(\chi\); their centered differences have the same adjoint sign as
\(\chi\). Keeping both oriented pairs makes the real Gram entry
explicit without an extra complex-reality assumption:

\[
\begin{aligned}
&\left\langle
 \left[\frac{\Phi(3)-\Phi(-3)}2\right],
 \left[\frac{\Psi(3)-\Psi(-3)}2\right]\right\rangle\\
&=-\frac1{8c_2(t)}\operatorname{Re}\ell_2\Big[
 \mathcal G^{\Phi,\Psi}(t+6)-2\mathcal G^{\Phi,\Psi}(t)
       +\mathcal G^{\Phi,\Psi}(t-6)\\
&\hspace{43mm}
+\mathcal G^{\Psi,\Phi}(t+6)-2\mathcal G^{\Psi,\Phi}(t)
       +\mathcal G^{\Psi,\Phi}(t-6)\Big].
\end{aligned}
\tag{9}
\]

For \(\Phi=\Psi\) this is the positive norm with coefficient
\(-1/[4c_2(t)]\). In particular the bare selfcorrelator itself has
the sign

\[
\ell_2\mathcal G^{S_0,S_0}(t)
=-\frac1{N^3Z_N}\sum_a
 \left\|T^{(t-2)/2}T_{S_{0,a}}^{(2)}
                     T^{(N-t-2)/2}\right\|_2^2.
\tag{10}
\]

Replacing the negative second difference in (9) by a positive second
difference would be incorrect. At (1), the smallest separation in
(8)--(9) is \(t-6\ge6\). All two-step source strips remain disjoint.

The exact original source identities [5],

\[
\chi=\chi^E+\chi^B,\qquad
T_0=\gamma_0\chi^E,\qquad
S_0=\gamma_0(\chi^B-\chi^E),
\tag{11}
\]

give the following useful complete covariance reductions:

\[
\begin{aligned}
&\left\|\left[\frac{S_0(3)-S_0(-3)}2\right]\right\|^2\\
&=\frac{c_2(t+6)+c_2(t-6)-2c_2(t)}{4c_2(t)}
 -4\left\langle
 \left[\frac{\chi^E(3)-\chi^E(-3)}2\right],
 \left[\frac{\chi^B(3)-\chi^B(-3)}2\right]\right\rangle,
\end{aligned}
\tag{12}
\]

and

\[
\begin{aligned}
&\left\|\left[\frac{S_0(3)-S_0(-3)}2\right]\right\|^2
 \left\|\left[\frac{T_0(3)-T_0(-3)}2\right]\right\|^2
-\left\langle
 \left[\frac{S_0(3)-S_0(-3)}2\right],
 \left[\frac{T_0(3)-T_0(-3)}2\right]\right\rangle^2\\
&=\left\|\left[\frac{\chi^B(3)-\chi^B(-3)}2\right]\right\|^2
  \left\|\left[\frac{\chi^E(3)-\chi^E(-3)}2\right]\right\|^2
-\left\langle
 \left[\frac{\chi^B(3)-\chi^B(-3)}2\right],
 \left[\frac{\chi^E(3)-\chi^E(-3)}2\right]\right\rangle^2.
\end{aligned}
\tag{13}
\]

To check every mixed coefficient in (12)--(13), expand the norm of
the difference \(\chi^B-\chi^E\), use the unitarity of the original
\(\gamma_0\), and expand the square of its pairing with \(\chi^E\).
The coefficients are respectively \(-4\) in (12) and
\((+1,+1,-2)-(-2,+1)\) in the cancellation leading to (13).
No constituent of \(\chi\) is deleted.

For completeness the signed interference in (12) is

\[
\begin{aligned}
&\left\langle
 \left[\frac{\chi^E(3)-\chi^E(-3)}2\right],
 \left[\frac{\chi^B(3)-\chi^B(-3)}2\right]\right\rangle\\
&=\frac1{8c_2(t)}\operatorname{Re}\ell_2\Big[
 \mathcal G^{\chi^E,\chi^B}(t+6)
 -2\mathcal G^{\chi^E,\chi^B}(t)
 +\mathcal G^{\chi^E,\chi^B}(t-6)\\
&\hspace{43mm}
+\mathcal G^{\chi^B,\chi^E}(t+6)
 -2\mathcal G^{\chi^B,\chi^E}(t)
 +\mathcal G^{\chi^B,\chi^E}(t-6)\Big].
\end{aligned}
\tag{14}
\]

The sign in (14) differs from (9), because the bare electric and
magnetic currents have the coherent adjoint of \(\chi\), while their
centered differences have its opposite. The full two orientations
are present in both identities. The inherited strict electric/magnetic
Gram [5] supplies no upper bound making the right side of (13) small
relative to the original signal, and no sign making (12) a bound by
the \(\chi\)-only term.

## 4. One filtered derivative in the physical determinant

Only the electric derivative is reconstructed in the original
determinant. Its complete probe is the displayed original combination
\(\gamma_0[\chi]-(c_1/c_2)[\chi]\), whose squared norm is
\(1-c_1^2/c_2^2\). Direct substitution in (6) gives

\[
\begin{aligned}
\frac{c_1\tau_2-c_2\tau_1}{c_2^2}
=-\int_{\mathbb R}
 \frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
 \left\langle\gamma_0[\chi]-\frac{c_1}{c_2}[\chi],
 T^{is}\left[\frac{T_0(3)-T_0(-3)}2\right]T^{-is}
 \right\rangle.
\end{aligned}
\tag{15}
\]

For this full probe the two moments needed by the centered Gram
enclosure are the first kernel moment and the following second
kernel moment. The latter is the explicit convolution computed in
the kernel theorem:

\[
\int_{\mathbb R}
 \frac{s\cosh(\pi s/6)/12-\sinh(\pi s/6)/(6\sqrt3)}
      {\sinh(\pi s/2)}
 \left\langle\gamma_0[\chi]-\frac{c_1}{c_2}[\chi],
 T^{is}\left(\gamma_0[\chi]-\frac{c_1}{c_2}[\chi]\right)T^{-is}
 \right\rangle ds.
\tag{16}
\]

The scalar kernel in (16) takes its continuous value
\(1/(6\pi)-1/(18\sqrt3)\) at zero. It has total mass \(1/9\).
In either moment its integrand expands exactly as

\[
\begin{aligned}
&\left\langle\gamma_0[\chi]-\frac{c_1}{c_2}[\chi],
 T^{is}\left(\gamma_0[\chi]-\frac{c_1}{c_2}[\chi]\right)T^{-is}
 \right\rangle\\
&=\left(1+\frac{c_1^2}{c_2^2}\right)
       \langle[\chi],T^{is}[\chi]T^{-is}\rangle
 -2\frac{c_1}{c_2}
       \langle[\chi],\gamma_0T^{is}[\chi]T^{-is}\rangle.
\end{aligned}
\tag{17}
\]

The mixed \(\gamma_0\) moment has not been replaced by the ordinary
moment times \(c_1/c_2\). Such a relation is not supplied by the
original source theorem.

The centered three-column Gram inequality now gives the complete
original signal-normalized enclosure:

\[
\begin{aligned}
&\left|
 \frac{c_1\tau_2-c_2\tau_1}{c_2^2}
 +\frac{\displaystyle
  \int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
  \left\langle\gamma_0[\chi]-\frac{c_1}{c_2}[\chi],
  T^{is}\left(\gamma_0[\chi]-\frac{c_1}{c_2}[\chi]\right)T^{-is}
  \right\rangle}
 {1-c_1^2/c_2^2}
 \left\langle\gamma_0[\chi]-\frac{c_1}{c_2}[\chi],
     \left[\frac{T_0(3)-T_0(-3)}2\right]\right\rangle
 \right|^2\\
&\le
 \Bigg[
 \int_{\mathbb R}
 \frac{s\cosh(\pi s/6)/12-\sinh(\pi s/6)/(6\sqrt3)}
      {\sinh(\pi s/2)}
 \left\langle\gamma_0[\chi]-\frac{c_1}{c_2}[\chi],
 T^{is}\left(\gamma_0[\chi]-\frac{c_1}{c_2}[\chi]\right)T^{-is}
 \right\rangle ds\\
&\hspace{7mm}
 -\frac{\displaystyle
 \left(\int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
 \left\langle\gamma_0[\chi]-\frac{c_1}{c_2}[\chi],
 T^{is}\left(\gamma_0[\chi]-\frac{c_1}{c_2}[\chi]\right)T^{-is}
 \right\rangle\right)^2}
 {1-c_1^2/c_2^2}
 \Bigg]\\
&\quad\cdot
 \Bigg[
 \left\|\left[\frac{T_0(3)-T_0(-3)}2\right]\right\|^2
 -\frac{\displaystyle
 \left\langle\gamma_0[\chi]-\frac{c_1}{c_2}[\chi],
     \left[\frac{T_0(3)-T_0(-3)}2\right]\right\rangle^2}
 {1-c_1^2/c_2^2}
 \Bigg].
\end{aligned}
\tag{18}
\]

Both square brackets are nonnegative. The coarse signed pairing
appearing here is explicitly given by (7), and its norm by (9).
Equation (18) is a signed interval only when those actual quantities
are bounded. It has not established that this interval excludes zero.
In particular it has not inserted a filter on the unfiltered \(\chi\)
column merely to obtain a second positive factor.

## 5. The numerator requires two independent histories

The full antisymmetric tensor identity inherited from [4] fixes the
normalization. Applying (6) in its two independent factors gives

\[
\begin{aligned}
\frac{s_2\tau_1-s_1\tau_2}{c_2^2}
={}&\frac12\int_{\mathbb R^2}
 \frac{3\,ds\,du}
 {144[\cosh(\pi s/3)+1/2][\cosh(\pi u/3)+1/2]}\\
&\cdot\Bigg\langle
 [\chi]\otimes\gamma_0[\chi]
       -\gamma_0[\chi]\otimes[\chi],\\
&\quad
 T^{is}\left[\frac{S_0(3)-S_0(-3)}2\right]T^{-is}
 \otimes T^{iu}\left[\frac{T_0(3)-T_0(-3)}2\right]T^{-iu}\\
&\quad-
 T^{is}\left[\frac{T_0(3)-T_0(-3)}2\right]T^{-is}
 \otimes T^{iu}\left[\frac{S_0(3)-S_0(-3)}2\right]T^{-iu}
 \Bigg\rangle.
\end{aligned}
\tag{19}
\]

To expose both factors of two, first pair the left antisymmetric
tensor with the single ordered tensor \([\Phi]\otimes[\Psi]\).
Its value is
\(\langle[\chi],[\Phi]\rangle\langle\gamma_0[\chi],[\Psi]\rangle
-\langle\gamma_0[\chi],[\Phi]\rangle\langle[\chi],[\Psi]\rangle\).
Antisymmetrizing the right tensor doubles it. Likewise,

\[
\begin{aligned}
&\frac12\|[\chi]\otimes\gamma_0[\chi]
              -\gamma_0[\chi]\otimes[\chi]\|^2
       =1-\frac{c_1^2}{c_2^2},\\
&\frac12\left\|
 \left[\frac{S_0(3)-S_0(-3)}2\right]
       \otimes\left[\frac{T_0(3)-T_0(-3)}2\right]
-\left[\frac{T_0(3)-T_0(-3)}2\right]
       \otimes\left[\frac{S_0(3)-S_0(-3)}2\right]\right\|^2\\
&=\left\|\left[\frac{S_0(3)-S_0(-3)}2\right]\right\|^2
  \left\|\left[\frac{T_0(3)-T_0(-3)}2\right]\right\|^2
-\left\langle
 \left[\frac{S_0(3)-S_0(-3)}2\right],
 \left[\frac{T_0(3)-T_0(-3)}2\right]\right\rangle^2.
\end{aligned}
\tag{20}
\]

The right side of the second identity is also exactly (13).
It contains the original signed electric/magnetic interference.

The multiplier in (19) is

\[
\frac1{[3+4\sinh^2 E][3+4\sinh^2 E']},
\tag{21}
\]

where \(E,E'\) are the logarithmic transfer-eigenvalue ratios of
the two independent histories. It is bounded by \(1/9\).
It is not the one-history multiplier
\(1/[3+4\sinh^2 E]^2\) associated with the convolution in (16).
The exact positive scalar complement is

\[
\begin{aligned}
&\frac19-\frac1{[3+4\sinh^2 E][3+4\sinh^2 E']}\\
&=\frac12\left[
 \left(\frac13-\frac1{3+4\sinh^2 E}\right)
 \left(\frac13+\frac1{3+4\sinh^2 E'}\right)
+\left(\frac13+\frac1{3+4\sinh^2 E}\right)
 \left(\frac13-\frac1{3+4\sinh^2 E'}\right)\right].
\end{aligned}
\tag{22}
\]

No identification of the two histories is made in this equality.

For a directly usable centered enclosure, apply the adjacent
three-column Gram theorem in this complete tensor space to the
two displayed antisymmetric tensors in (19). Every moment required
by that application is given explicitly as follows. The first
reconstruction moment divided by two is

\[
\begin{aligned}
&\left(
 \int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
 \langle[\chi],T^{is}[\chi]T^{-is}\rangle
 \right)^2\\
&\qquad-
 \left(
 \int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
 \langle[\chi],\gamma_0T^{is}[\chi]T^{-is}\rangle
 \right)^2.
\end{aligned}
\tag{23}
\]

The second reconstruction moment divided by two is

\[
\begin{aligned}
&\left(
 \int_{\mathbb R}
 \frac{s\cosh(\pi s/6)/12-\sinh(\pi s/6)/(6\sqrt3)}
      {\sinh(\pi s/2)}
 \langle[\chi],T^{is}[\chi]T^{-is}\rangle ds
 \right)^2\\
&\qquad-
 \left(
 \int_{\mathbb R}
 \frac{s\cosh(\pi s/6)/12-\sinh(\pi s/6)/(6\sqrt3)}
      {\sinh(\pi s/2)}
 \langle[\chi],\gamma_0T^{is}[\chi]T^{-is}\rangle ds
 \right)^2.
\end{aligned}
\tag{24}
\]

The appearance of the one-history second moment inside each separate
squared integral in (24) does not collapse the two histories. It is
the square of the tensor-product reconstruction, acting separately
on each history.

The unfiltered pairing divided by two, which is the signed coarse
center before multiplication by its current moment, is exactly

\[
\begin{aligned}
&\left\langle[\chi],
 \left[\frac{S_0(3)-S_0(-3)}2\right]\right\rangle
 \left\langle\gamma_0[\chi],
 \left[\frac{T_0(3)-T_0(-3)}2\right]\right\rangle\\
&\quad-
 \left\langle\gamma_0[\chi],
 \left[\frac{S_0(3)-S_0(-3)}2\right]\right\rangle
 \left\langle[\chi],
 \left[\frac{T_0(3)-T_0(-3)}2\right]\right\rangle.
\end{aligned}
\tag{25}
\]

Each bracket is an actual original correlated signed readout in (7).
In the centered Gram inequality, the center for
\((s_2\tau_1-s_1\tau_2)/c_2^2\) is (23) times (25), divided by
\(1-c_1^2/c_2^2\). The squared error is bounded by the product of the
following two fully specified nonnegative quantities:

\[
\begin{aligned}
&\left(
 \int_{\mathbb R}
 \frac{s\cosh(\pi s/6)/12-\sinh(\pi s/6)/(6\sqrt3)}
      {\sinh(\pi s/2)}
 \langle[\chi],T^{is}[\chi]T^{-is}\rangle ds
 \right)^2\\
&-
 \left(
 \int_{\mathbb R}
 \frac{s\cosh(\pi s/6)/12-\sinh(\pi s/6)/(6\sqrt3)}
      {\sinh(\pi s/2)}
 \langle[\chi],\gamma_0T^{is}[\chi]T^{-is}\rangle ds
 \right)^2\\
&-
\frac1{1-c_1^2/c_2^2}
\Bigg[
 \left(
 \int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
 \langle[\chi],T^{is}[\chi]T^{-is}\rangle
 \right)^2
 -
 \left(
 \int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
 \langle[\chi],\gamma_0T^{is}[\chi]T^{-is}\rangle
 \right)^2
\Bigg]^2
\end{aligned}
\tag{26}
\]

and

\[
\begin{aligned}
&\left\|\left[\frac{S_0(3)-S_0(-3)}2\right]\right\|^2
 \left\|\left[\frac{T_0(3)-T_0(-3)}2\right]\right\|^2
-\left\langle
 \left[\frac{S_0(3)-S_0(-3)}2\right],
 \left[\frac{T_0(3)-T_0(-3)}2\right]\right\rangle^2\\
&-\frac1{1-c_1^2/c_2^2}
 \Bigg[
 \left\langle[\chi],
 \left[\frac{S_0(3)-S_0(-3)}2\right]\right\rangle
 \left\langle\gamma_0[\chi],
 \left[\frac{T_0(3)-T_0(-3)}2\right]\right\rangle\\
&\hspace{29mm}-
 \left\langle\gamma_0[\chi],
 \left[\frac{S_0(3)-S_0(-3)}2\right]\right\rangle
 \left\langle[\chi],
 \left[\frac{T_0(3)-T_0(-3)}2\right]\right\rangle
 \Bigg]^2.
\end{aligned}
\tag{27}
\]

To verify the factors, the full first tensor norm is
\(2(1-c_1^2/c_2^2)\), each tensor reconstruction moment is twice
(23) or (24), and its unfiltered and filtered mixed pairings are
twice (25) and twice the left side of (19). The factor \(1/4\)
from squaring the latter pairing cancels the factor \(2\) in each
covariance factor. This yields exactly (26) times (27), with no
remaining factor of two.

Equations (23)--(27) are an explicit signed enclosure, not an
orientation inferred from diagonal positivity. Nonnegativity of
(26) is all that is asserted: strict current noncommutation does
not force two distinct absolute transfer energies and therefore
does not force strictly positive filter variance. Neither (26)
nor (27) is proved small. The signed center (25) remains unevaluated
at the actual prescribed coupling and candidate masses.

There is a further exact cancellation within these same complete
sources. Using \(S_0=\gamma_0\chi-2T_0\) before applying the two
independent reconstruction kernels gives

\[
\begin{aligned}
&\left[\frac{S_0(3)-S_0(-3)}2\right]
 \otimes\left[\frac{T_0(3)-T_0(-3)}2\right]
-\left[\frac{T_0(3)-T_0(-3)}2\right]
 \otimes\left[\frac{S_0(3)-S_0(-3)}2\right]\\
&=\gamma_0\left[\frac{\chi(3)-\chi(-3)}2\right]
 \otimes\left[\frac{T_0(3)-T_0(-3)}2\right]
-\left[\frac{T_0(3)-T_0(-3)}2\right]
 \otimes\gamma_0\left[\frac{\chi(3)-\chi(-3)}2\right].
\end{aligned}
\tag{27a}
\]

The two electric/electric tensor terms have coefficients \(-2,+2\)
and cancel exactly, including after the independent kernels.
The source Gram factor in (20), however, becomes the identical
quantity

\[
\begin{aligned}
&\frac{c_2(t+6)+c_2(t-6)-2c_2(t)}{4c_2(t)}
 \left\|\left[\frac{\chi^E(3)-\chi^E(-3)}2\right]\right\|^2\\
&\quad-
 \left\langle
 \left[\frac{\chi(3)-\chi(-3)}2\right],
 \left[\frac{\chi^E(3)-\chi^E(-3)}2\right]\right\rangle^2.
\end{aligned}
\tag{27b}
\]

Expanding \(\chi=\chi^B+\chi^E\) in (27b) recovers the
right side of (13), with both electric/magnetic cross terms
retained. The signed coarse center (25) becomes exactly

\[
\begin{aligned}
&\frac{c_1(t+3)-c_1(t-3)}{2c_2(t)}
 \left\langle\gamma_0[\chi],
     \left[\frac{T_0(3)-T_0(-3)}2\right]\right\rangle\\
&\quad-
 \frac{c_2(t+3)-c_2(t-3)}{2c_2(t)}
 \left\langle[\chi],
     \left[\frac{T_0(3)-T_0(-3)}2\right]\right\rangle.
\end{aligned}
\tag{27c}
\]

After reconstruction the corresponding exact scalar identity is

\[
\frac{s_2\tau_1-s_1\tau_2}{c_2^2}
=\frac{(\partial_0^c c_1)\tau_1-(\partial_0^c c_2)\tau_2}{c_2^2}.
\tag{27d}
\]

Neither covariance factor (26)--(27) disappears under this
rewriting. The remaining complete electric norm and its two signed
mixed readouts are not determined by the complete-current moments.
Thus the cancellation supplies no physical sign at the original
unequal cut.

## 6. Full Ward defect and all parameter responses remain

The inherited complete physical-strip Ward theorem [2] gives

\[
T_{B_0}^{(4)}
=-\frac{T^2T_{S_0}^{(2)}-T_{S_0}^{(2)}T^2}{2}
 -mTT_\chi^{(2)}T.
\tag{28}
\]

It is proved after integration of the entire unfixed physical strip,
including the point-split cubic source and all coincident contacts.
It is not an equality of unintegrated coincident source polynomials.
At the original cut its exact normalized form is

\[
[B_0]=
-\int_{\mathbb R}
 \frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
 T^{is}\left[\frac{S_0(3)-S_0(-3)}2\right]T^{-is}
 -m[\chi].
\tag{29}
\]

Thus using the complete \(S_0,T_0\) sources in (19) retains the
original full \(B_0\) response through its proven Ward identity.
The original signed relations remain

\[
\begin{aligned}
s_i+b_i+mc_i&=0,\\
\frac{s_2\tau_1-s_1\tau_2}{c_2^2}
&=m\,\frac{c_1\tau_2-c_2\tau_1}{c_2^2}
  +\frac{b_1\tau_2-b_2\tau_1}{c_2^2},\\
2\,\frac{c_1\tau_2-c_2\tau_1}{c_2^2}
&=\frac{c_1\partial_0^c c_1-c_2\partial_0^c c_2}{c_2^2}
  +\frac{c_1b_2-c_2b_1}{c_2^2}.
\end{aligned}
\tag{30}
\]

The explicit \(m\) in (29)--(30) does not remove the original
interacting mass dependence from any column or moment.

For clarity, the globally defined complete mass insertion inherited
from [6] is
\(\Sigma=\tfrac12\sum_x\lambda_x^TC\lambda_x\).
For any pair of the original mass-independent source polynomials,
including the complete \(B_0\), the full connected response is

\[
\partial_m\langle\Phi_t\Psi(0)^T\rangle
=-\langle\Phi_t\Psi(0)^T\Sigma\rangle
 +\langle\Phi_t\Psi(0)^T\rangle\langle\Sigma\rangle.
\tag{31}
\]

All mass insertions coincident with either source remain. With the
original linear \(\chi\) probe, the full \(B_0\) response retains its
four- and six-gluino minors. If both displayed sources are \(B_0\),
(31) also retains its eight-gluino term from the two cubic sources
and the quadratic mass insertion. It is the globally
valid derivative of the full Pfaffian/Berezin polynomial; neither
term is justified by a conditional inverse at a zero of the Wilson
matrix. The oriented Pfaffian is never replaced by its modulus.

Since the gauge weight is \(\exp(-\beta S_W/4)\), the corresponding
coupling response is

\[
\begin{aligned}
\partial_\beta\langle\Phi_t\Psi(0)^T\rangle
={}&\left\langle
  (\partial_\beta\Phi_t)\Psi(0)^T
 +\Phi_t(\partial_\beta\Psi(0))^T\right\rangle\\
&-\frac14\langle\Phi_t\Psi(0)^TS_W\rangle
 +\frac14\langle\Phi_t\Psi(0)^T\rangle\langle S_W\rangle.
\end{aligned}
\tag{32}
\]

If either source is \(B_0\), its complete explicit source derivative
is included; in particular the cubic coefficient
\(g^2/4=1/\beta\) differentiates to \(-1/\beta^2\).
No coefficient of that source is frozen.

The moments in (18), (23)--(27) depend on \(T\), every complete marked
strip, and the normalization \(Z_Nc_2(t)\). Their parameter
derivatives are not obtained from a fixed-mass contraction by
freezing any of these factors. Whenever a derivative of a physical
rewriting is needed, it is the derivative of the identical original
polynomial integral with (31)--(32), including its partition and
current-normalization terms. The coefficientwise enclosures from
PR 211 justify regularity only. Products in (19), (23)--(27), and
(30) retain independent complete gauge histories; their squares
retain the required independent copies.

## 7. Proved scope and missing physical estimate

The new specialization is the signed joint-kernel enclosure (18)
and (19)--(27). Equations (7)--(14) reduce its coarse signed centers
and local source covariance entries to original separated two-current
correlations. The modular current moments in (16)--(17) and
(23)--(26) remain additional unevaluated functionals of the same
complete physical current; no local correlation evaluation or
PR 211 coefficient budget is claimed to bound them. The unequal-cut source signs,
the inherited longitudinal tensor algebra, the positivity of the
full transfer, and the complete Ward identity are imported; they
are not claimed again as new acceptance results.

A usable determinant certificate requires the radius in (18) to be
strictly below its actual nonzero signed center at the same mass.
A Ward bracket requires an actual signed enclosure on opposite
sides at admissible masses. A controlled-residual alternative
requires an actual nonzero determinant together with an error
small enough for \(N|\mathfrak m_N|\to0\). Merely bounding an error
relative to \(c_2^2\) by a quantity tending to zero does not compare
it to an unevaluated determinant or Wronskian signal.

No such strict comparison, endpoint pair, or residual is proved
here. In particular none of these exact finite-regulator identities
supplies the family

\[
g_N^2=\frac1{\log N},\qquad
|m_N|\le\frac1{2592},\qquad
c_1(m_N)\tau_2(m_N)-c_2(m_N)\tau_1(m_N)\ne0,\qquad
N\mathfrak m_N(m_N)\longrightarrow0.
\tag{33}
\]

No physical integral at \(N=36\) has been evaluated. Any finite
algebra verification of the displayed identities is a method check,
not an asymptotic physical endpoint. No ledger or rubric is edited;
no PR 216 source is used.

## 8. Exact verification

[verify_signed_current_enclosure.py](verify_signed_current_enclosure.py)
passes four exact symbolic method groups: the four ordered source
placements and original unequal arcs; complete electric/magnetic
covariance cancellation, including (27a)--(27d); the full determinant
probe with its distinct ordinary and \(\gamma_0\) moments; and the
independent-history tensor pairing, covariance identity, complement,
and factors of two. Six immutable-source byte and Git-blob checks
are reported separately. These calculations test the displayed
identities and do not evaluate a physical expectation or acceptance
margin.

## Immutable sources

All six files are copied byte-for-byte from the input commit and
listed with their complete repository paths and Git blobs in
[source_registry.json](source_registry.json).

1. [Complete temporal source reconstruction](inputs/complete_temporal_source_reconstruction.md),
   Git blob c51a4275d6e4d6c0ab545a66a05e781a976a89e5.
2. [Full Ward-defect adjoint and strip identity](inputs/full_ward_defect_adjoint.md),
   Git blob fe4608211f6a5f446ec334451e326bb1cb7d63e3.
3. [Physical determinant-defect Gram](inputs/physical_defect_gram.md),
   Git blob b514eea78ffacb05182cb03a4b7942662cfb247e.
4. [Complete longitudinal mass Gram](inputs/complete_longitudinal_mass_gram.md),
   Git blob 544f2c8aa1a995a28ba4f6ff73e38355e765e1bf.
5. [Original electric/magnetic derivative Gram](inputs/original_electric_magnetic_derivative_gram.md),
   Git blob 49fd560fd968239f5afb3151bdc0604fcf739097.
6. [Complete integrated mass response](inputs/complete_integrated_mass_response.md),
   Git blob 8332761b54d4d15f704bfa08fb904b2a934a8242.
