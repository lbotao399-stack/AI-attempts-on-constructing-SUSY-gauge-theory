# Complete coarse coefficient energy for the physical-relative compensation

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, background/locality agent.
Task stage45-curved-history-20261124, [Issue 96](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/96),
under parent Issue 72. Scientific input:
22fc7463f74da9aeb68d1882bbc27232365b4a8d.

The complete physical-relative reference difference is computed before
integration, including its term constant in all fine variables and
its entire fine-linear term. This gives an actual scalar energy
envelope for its centered remainder, with every terminal coarse
Taylor coefficient and every original word support. It is not a
bound on an unspecified generated scalar output.

## 1. Exact source action, relative comparison and affine terms

Use the source definitions of
[the positive reference](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22fc7463f74da9aeb68d1882bbc27232365b4a8d/n1/research/stage40_20261124/reference/positive_compact_reference.md),
[its finite positive localization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22fc7463f74da9aeb68d1882bbc27232365b4a8d/n1/research/stage40_connected_20261124/compact/positive_reference_localization.md),
and the
[direct-list relative error](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22fc7463f74da9aeb68d1882bbc27232365b4a8d/n1/research/stage40_connected_20261124/compact/all_depth_relative_centering.md).
The full normalized history and coupling convention are those of
[curved_relative_precision.md](curved_relative_precision.md), extending
the frozen
[PR95 scalar history theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/51eed26cea31f52bb42cce5756032b9149c377b2/n1/research/stage45_energy_rough_20261124/background/fixed_group_scalar_precision.md).

For \(k\) fixed and \(L=3^k\), retain the coherent staircase
\(E_0(z)=E_k(U_k(z))\), with the complete terminal chart
\[
 U_{k,e}(z)=U_{k,e}(0)
                \exp\!\left(\frac i2\sum_{a=1}^3z_e^a\sigma_a\right),
                 \qquad |z_e^a|\le\rho .
\tag{1}
\]
All fine variables remain real and principal:
\[
 U_{0,e}=E_{0,e}(z)e^{iv_{0,e}^a\sigma_a/2},
                         \qquad |v_{0,e}|\le2\pi .
\tag{2}
\]
Reversed transports at complex \(z\) mean group inverses.
No complex conjugation of a Taylor variable occurs.

In the finite positive reference, replace each plaquette by
\(E_{0,p}(z)^{-1}U_{0,p}\), and keep every connecting path
unchanged. The exact initial difference is
\[
\begin{split}
 S_{j,\le R}^+(E_0(z)e^{iv_0})
 -S_{j,\le R}^{+,{\rm rel}}(E_0(z);E_0(z)e^{iv_0})
 ={}&S_{j,\le R}^+(E_0(z))\\
 &+(\nabla_{v_0}S_{j,\le R}^+)(E_0(z))\cdot v_0
       +\sum_\omega R_\omega(z,v_0).
\end{split}
\tag{3}
\]
Here \(R\) is the original positive length cutoff, distinct
from the grouping length \(L\). The relative action has zero
value and derivative at its coherent point. Each \(R_\omega\)
is the centered difference of one complete normalized Wilson
word from the actual direct positive list.

The first term on the right of (3) is constant only in the
fine variables. It is a function of the terminal coarse
field, including all of its Taylor coefficients. It is
not a field-independent vacuum factor. The second term
is the complete fine-linear force and is generally nonzero.
Both remain in the exact physical density, divided by
the original starting \(g_0^2\).

The omitted positive tail is retained exactly:
\[
 e^{-S_j^+/g_0^2+V_j}
 =e^{-S_{j,\le R}^+/g_0^2+
                      V_j-S_{j,>R}^+/g_0^2}.
\tag{4}
\]
Every original Majorana coefficient, source, contact and
normalization multiplies (3)--(4) unchanged. A stationary
equation for the full action, if subsequently established,
must include the force of this entire tail.

## 2. The complete coarse series of one centered word

Take one original normalized Wilson word with coefficient
\(\beta_\omega\) and assigned fine length \(\ell_\omega\).
All repeated links and winding occurrences count in this
length. Its relative version inserts at most two fixed
plaquette matrices \(E_{0,p}^{\pm1}\). Let
\(\delta\) be the maximum real terminal plaquette chord.
At the complete component radius (1),
\[
 \|E_{0,p}^{\pm1}-1\|_\rho
                  \le\delta+e^{6\rho}-1.
\tag{5}
\]
This includes the constant coefficient. A terminal
plaquette has four full links with three Pauli coordinates
each and generator norm \(1/2\). The real base and all
holonomies are arbitrary unitary matrices.

Telescope the two fixed insertions, producing at most two
complete terms. Each has one defect bounded by (5).
All other fine word factors and both possible fixed
plaquette insertions have the conservative majorant
\[
                    e^{(3\rho/2)(\ell_\omega+8)}.
\tag{6}
\]
The eight additional coarse factors have not been omitted.
Fine exponentials at real \(tv_0\) remain unitary.

Along \(v_0\mapsto tv_0\), the first and second derivatives
of each occurrence have norms at most \(|v_e|/2\) and
\(|v_e|^2/4\). Two telescoping terms and the integral
Taylor remainder \(\int_0^1(1-t)\,dt=1/2\) therefore give
the full coefficient estimate
\[
\boxed{\;
 \|R_\omega(z,v_0)\|_\rho
 \le
 |\beta_\omega|(\delta+e^{6\rho}-1)
     e^{(3\rho/2)(\ell_\omega+8)}
     \frac{\ell_\omega^2}{4}
           \sum_{e\in W_\omega}|v_{0,e}|^2 .
 \;}
\tag{7}
\]
Here \(W_\omega\) contains every original fine integration
link of that complete word. Assigning the full parent pair
support to a diagonal word is allowed and only enlarges
the displayed right side. The estimate follows from
\[
 \left(\sum_{\rm occurrences}|v_e|\right)^2
            \le\ell_\omega^2\sum_{e\in W_\omega}|v_e|^2.
\tag{8}
\]
All coarse coefficients are summed before (7) is used.
This is not a derivative estimate after averaging fine fields.
It holds on the entire original principal domain.
If the word has just one fixed plaquette insertion, the
factor \(\ell_\omega^2/4\) in (7) is
\(\ell_\omega^2/8\). Keep this actual one-insertion
improvement for the length-four quartic word; it is
needed for the source's direct-list coefficient 144.

For the same word, the complete difference before centering
has fine-constant coefficient bounded by
\[
 2|\beta_\omega|(\delta+e^{6\rho}-1)
                      e^{(3\rho/2)(\ell_\omega+8)}.
\tag{9}
\]
The sum of the absolute coefficients of all its scalar
fine-linear coordinates is at most
\[
 3|\beta_\omega|(\delta+e^{6\rho}-1)\ell_\omega
                      e^{(3\rho/2)(\ell_\omega+8)}.
\tag{10}
\]
The factor three in (10) retains every Pauli coordinate.
For a one-insertion word, both (9) and (10) also
improve by the same factor one half.
In a fixed real fine direction one may instead bound the
linear form by the same expression without that three,
with \(\ell_\omega\) replaced by
\(\sum_{\rm occurrences}|v_e|\). Equations (9)--(10)
bound retained terms; they do not remove them from (3).

## 3. Actual supports and the direct finite list

Retain the source's \(a_z,A,M,N,\sigma_+\):
\[
 |a_z|\le Ae^{-\sigma_+|z|_1},\qquad
 \sum_z|a_z|\le M,\qquad V_N=(2N+3)^4 .
\tag{11}
\]
Every integer displacement uses its actual original
translation-covariant reversal path; winding labels are
not identified before their transports.

Keep separate the complete geometric word footprint and
\(W_\omega\), its actual integration links. The former
includes every original forest edge and transport before
the exact forest trivialization. The direct-list constants
below are geometric-edge root bounds on that complete
footprint: the \(\ell_\omega\) translated-anchor bound
and the finite-core \(V_N\) count apply to any geometric
edge. Only after those counts do we restrict the energy
sum to \(W_\omega\). A bound rooted just on \(W_\omega\)
would not by itself justify the filled support conversion.

Use the following exact word grouping for the finite
compensation list.

- Combine the local \(\|f_p\|_2^2\) coefficient and translated
  tail diagonals at that same plaquette. Its nonconstant
  normalized word has coefficient magnitude at most
  \(c+M^2\) and length eight. This translation is exact
  because the diagonal transport cancels inside the trace.
- Keep the quartic words with coefficient magnitudes four
  and one, and lengths four and eight.
- Expand each retained positive pair only for its compensation.
  At most eight nonconstant trace words suffice, each with
  coefficient magnitude at most \(|a_ya_z|\) and assigned
  length \(2(|y|_1+|z|_1)+8\). Constant differences cancel.
  The underlying positive pair remains one complete atom.
- Expand the finite-core compensation into its complete
  four normalized trace words for each ordered pair
  \(|y|_1,|z|_1\le N\), each with coefficient magnitude
  \(|a_ya_z|/2\). Its assigned length is at most \(4N+8\).
  The positive core square itself remains whole with its
  original box support \(V_N\); it is not replaced by those
  separate error supports in the Gaussian cut.

For an individual compensation word, fill every terminal
\(L\)-cell that its complete original path visits with
all its history sites and its terminal root arguments.
Its support \(Y_\omega\) contains every variable in (7).
This gives the explicit upper bound
\[
                  |Y_\omega|
                   \le(k+1)L^4(\ell_\omega+1).
\tag{12}
\]
The coarse arguments of every inserted \(E_{0,p}\) are
among these cells, since its corresponding physical
plaquette was already in the word. The extra \(+1\)
in (12) is retained in every following exponent.

A fixed terminal cell has at most \(8L^4\) incident
starting oriented edges. Thus a bound rooted at one
original fine edge converts to a terminal-cell-rooted
sum with factor at most \(8L^4\). This pays an endpoint
on either side of a cell boundary. Filled supports,
all history tags, and periodic occurrence multiplicities
are retained. The new compensation supports do not
replace the larger original positive-core support.

## 4. An explicit full weighted energy row

The energy-component support exponent is \(1024a\), not
the smaller exponent \(a\) used elsewhere for clusters.
All exponentials below pay \(1024a|Y_\omega|\).
The complete word length moments are
\[
\begin{split}
T_2(q)={}&
 \frac{64q(1+q)^6(1+16q+q^2)}{(1-q)^{10}}
 +\frac{512q(1+q)^7}{(1-q)^9}
 +64\left(\frac{1+q}{1-q}\right)^8,\\
T_3(q)={}&
 \frac{128q(1+q)^5(1+48q+262q^2+48q^3+q^4)}{(1-q)^{11}}\\
&+\frac{1536q(1+q)^6(1+16q+q^2)}{(1-q)^{10}}
 +\frac{6144q(1+q)^7}{(1-q)^9}
 +512\left(\frac{1+q}{1-q}\right)^8 .
\end{split}
\tag{13}
\]
They equal, respectively, the sums of the second and third
powers of \(2(|y|_1+|z|_1)+8\), weighted by
\(q^{|y|_1+|z|_1}\) over all \(y,z\in\mathbb Z^4\).
These are the source's exact positive geometric sums.

Choose positive \(a,\rho\) with
\[
       2048a(k+1)L^4+3\rho<\sigma_+/2.
\tag{14}
\]
For example the explicit choices
\[
       a\le\frac{\sigma_+}{16384(k+1)L^4},
       \qquad \rho\le\frac{\sigma_+}{24}
\tag{15}
\]
satisfy (14). No coupling is used in these choices.

Let \(\lambda_\omega(\rho)\) be the coefficient on the
right of (7), with its stated one-insertion improvement
where applicable, including the actual multiplier
\(g_{\max}^2/g_0^2\) from the dimensionless group action.
Then the complete rooted energy row satisfies
\[
\begin{split}
&\sup_X\sum_{\omega:X\in Y_\omega}
             e^{1024a|Y_\omega|}\lambda_\omega(\rho)\\
&\le
 \frac{g_{\max}^2}{g_0^2}(\delta+e^{6\rho}-1)\,8L^4
 \Bigg\{
 e^{9216a(k+1)L^4+24\rho}
 \left[
 96(c+M^2)+144+
 12A^2 T_3\!\left(e^{-\sigma_+
                       +2048a(k+1)L^4+3\rho}\right)
 \right]\\
&\hspace{36mm}
 +3M^2V_N(4N+8)^2
 e^{1024a(k+1)L^4(4N+9)+(6N+24)\rho}
 \Bigg\}.
\end{split}
\tag{16}
\]
To verify every factor, use the source direct-list energy row
\[
 C_{\rm fin}=96(c+M^2)+144+
      12A^2T_3(e^{-\sigma_+})+3M^2V_N(4N+8)^2 .
\tag{17}
\]
The pointwise defect \(\delta\) becomes
\(\delta+e^{6\rho}-1\). Each original word receives
\(e^{(3\rho/2)(\ell+8)}\) and the support factor
\(e^{1024a(k+1)L^4(\ell+1)}\).
For pairs, substitute
\(q=e^{-\sigma_++2048a(k+1)L^4+3\rho}\)
in the original third moment. For the finite core,
retain its fixed maximum word length \(4N+8\) and its
full root-anchor count \(V_N\). The remaining common
factors are exactly those displayed in (16).

At \(\rho=0\), with support weights omitted, the original
geometric fine-edge row is bounded by the right side
below, and its restriction to actual integration links gives
\[
              \sum_{\omega:e\in W_\omega}\lambda_\omega(0)
                 \le(g_{\max}^2/g_0^2)C_{\rm fin}\delta .
\tag{18}
\]
There is no terminal-cell conversion factor in (18).
This is precisely the real compensation used by the
curved cut theorem.

All nonzero-error words have assigned length at least
four. Equations (9)--(10) are consequently at most,
respectively, one half and three times their coefficient
in (7). Thus one half of the right side of (16) bounds
the full rooted fine-constant difference, and three
times that side bounds its entire fine-linear coefficient
sum, with the same supports. Both remain physical
coarse functions as stipulated after (3).

## 5. The separate square-root moment required by the energy class

A rooted sum of \(\lambda_\omega\) is not a bound on the
sum of its square roots. Set \(D_\omega=3|W_\omega|\),
the number of actual real starting integration coordinates
in the energy support. It obeys \(D_\omega\le3\ell_\omega\).
For the original energy-component moment, the following
explicit estimate is valid:
\[
\begin{split}
&\sup_X\sum_{\omega:X\in Y_\omega}
 e^{1024a|Y_\omega|}(D_\omega+1)\sqrt{\lambda_\omega(\rho)}\\
&\le
 8L^4\frac{g_{\max}}{g_0}
        \sqrt{\delta+e^{6\rho}-1}
 \Bigg\{
 e^{9216a(k+1)L^4+12\rho}
 \Bigg[
 4800\bigl(\sqrt{c+M^2}+1\bigr)\\
&\hspace{33mm}
 +24A\left(
  3T_3\!\left(e^{-\sigma_+/2+
                       2048a(k+1)L^4+3\rho/2}\right)
  +T_2\!\left(e^{-\sigma_+/2+
                       2048a(k+1)L^4+3\rho/2}\right)
       \right)\Bigg]\\
&\hspace{20mm}
 +1248e^{5120a(k+1)L^4+9\rho}\\
&\hspace{20mm}
 +9A V_N(4N+8)(12N+25)
      \left(\frac{1+e^{-\sigma_+/2}}
                 {1-e^{-\sigma_+/2}}\right)^8
 e^{1024a(k+1)L^4(4N+9)+(3N+12)\rho}
 \Bigg\}.
\end{split}
\tag{19}
\]
The half-decay condition is explicit in (19).
Condition (14) makes both of its geometric sums converge.
No inequality interchanging a square root with an
infinite coefficient sum is used.

Here is the coefficient count.

For each word, the square root of (7) contributes
\(\ell/2\), while \(D_\omega+1\le3\ell+1\).
There are six orientations and at most \(\ell\)
translated word anchors through a fixed fine edge.
For the local length-eight coefficient and the quartic
length-eight word this gives
\[
              6\cdot8\cdot\frac82\cdot25=4800.
\tag{20}
\]
For the length-four word of coefficient four it gives
\[
              6\cdot4\cdot\frac42\cdot13\cdot\sqrt4=1248.
\tag{21}
\]
This uses the conservative two-insertion upper bound
for that word, so it also dominates the sharper
one-insertion coefficient used in (16)--(18).

For the positive pairs retain every nonconstant word
and use the complete bound
\[
       \sqrt{|a_ya_z|}
           \le A e^{-\sigma_+(|y|_1+|z|_1)/2}.
\tag{22}
\]
Eight word terms, six orientations, the word root
count, and \(\ell(3\ell+1)/2\) give
\(24A(3T_3+T_2)\), with the half-decay argument
displayed in (19). The unordered-pair sum has only
been enlarged to the complete ordered sum.

For a finite core pair the four square roots sum to
\[
 4\sqrt{|a_ya_z|/2}
       =2\sqrt2\,\sqrt{|a_ya_z|}
       \le3\sqrt{|a_ya_z|}.
\tag{23}
\]
Summing the full ordered finite core and then enlarging
its positive bound to all \(y,z\) gives
\[
 \sum_{y,z}\sqrt{|a_ya_z|}
 \le
 A\left(\frac{1+e^{-\sigma_+/2}}
             {1-e^{-\sigma_+/2}}\right)^8 .
\tag{24}
\]
Multiply (24) by six orientations, the original
\(V_N\) possible core anchors, and
\((4N+8)(12N+25)/2\). This is the last term in (19).
Thus the finite word count has been paid explicitly;
a bound on the sum of core coefficients alone has not
been used to bound their square roots.

Finally the common factor before these counts is
\[
 8L^4(g_{\max}/g_0)\sqrt{\delta+e^{6\rho}-1}
           e^{1024a(k+1)L^4+6\rho}.
\tag{25}
\]
Combining it with each word-length exponential gives
precisely (19). It pays both the \(+1\) in (12)
and the eight additional coarse factors in (6).

## 6. Exact use and the remaining obligations

The remainders in (7) are scalar and independent of
the fine Grassmann variables. Each one obeys an actual
global principal-domain energy envelope. If used in
the coefficient-energy component, each physical
factor \(\exp[-R_\omega/g_0^2]\) is charged once;
internal powers are not counted as additional
physical factors. In the \(g_{\max}\) convention,
the multiplier \(g_{\max}^2/g_0^2\) is already in
\(\lambda_\omega\).

For fixed \(k\), fixed permitted coupling ratios and
the explicit exponent domain (14), the right side
of (19) tends to zero as the actual curvature bound
and coarse radius tend to zero together. Thus any
specified positive scalar moment budget can be
checked against this fully stated function. The
constants and linear force in (3) remain separate
physical terms. A small centered error does not
bound those terms after division by \(g_0^2\).

This note bounds the known reference compensation
in the coherent chart. It does not substitute
\(v=A+w\) for the actual multiplicative SU(2)
stationary displacement, prove the full stationary
map, or control the measure-valued coarse
derivatives of an integrated rough density.
The kernels have not been differentiated on their
rough compact domains; their real exact potentials
remain in the companion positive comparison.

Neither (16) nor (19) supplies an envelope for an
unrelated generated scalar action. The actual
next-input inclusion, interacting tuning and
critical physical normalization remain open.
Every source family and scalar normalization is
unchanged, and no milestone point is claimed.
