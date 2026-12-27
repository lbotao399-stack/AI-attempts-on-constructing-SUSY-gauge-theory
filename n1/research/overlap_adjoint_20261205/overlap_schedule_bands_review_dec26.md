# Scope review of the spin projection with increasing smoothing orders

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2,
D07.2 and D10.2. Li Botao, operator.
OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
Distinct same-family internal AI scientific review of /root's proof.

**ACCEPT [Schedule bands §§1–4](overlap_schedule_bands_dec26.md)**
at blob **74bd292239c35addb62e0774ca61a0914f78a452**
on input **f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**
under the stated hypotheses. I checked all nine local pin hashes
and November PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
In particular I used

* [Fixed orders §§1–3](overlap_order_kernels_dec26.md)
  **2defd13a61842e148cf526e84dd05a93ce149c19**.
* [Bands](overlap_occupied_bands_dec24.md)
  **f7332454fb005e30cec2a97a8cb97eaced2631b5**.
* [Ends](overlap_occupied_ends_dec24.md)
  **3c27ff60b3809220492baf75556549295d15ff1b**.
* [Curved pairs](overlap_occupied_curvature_dec24.md)
  **c538a7143c6f641ae5ad171ee5424b01d4a746b8**.

**History.** Definition 3.1 uses the index at the incoming
level. The fine step $t$ occurs in (3) with multiplicity
$m_{s+1}+(m_t-m_{s+1})=m_t$. The extra width sum in (4)
is bounded by $1/2$ irrespective of the number of increases.
One full-width factor suffices for the four component bounds
in (5), since the graph uses its square. At $s=N$ the
empty product is one. In a step of ratio $L$, centering gives
the full alias $r=l+Lr'$ exactly once. Each column has cell
factor $L^{3/2}L^{-2}=L^{-1/2}$. This gives (2) with the
actual incoming graph, including changes in the index.
Rectangular (2) applies after the measured word, preserving
the saturated coefficients even at zero vacuum pairing.

**Projection.** The nonprincipal cone bound cancels the
factor $1/M$ against the worst graph pole. The even principal
filter has value one and zero first derivatives. In the
notation of §3, $d\cdot d=D(\omega-k)$, so the removed
denominator is two at zero. The grading fraction has zero
first derivative and the vector fraction $(Du+Ad)$ divided
by this denominator has derivative $1/2$ times the identity.
This gives (6) also at bare width. The real lower bound away
from the ball and the analytic derivative bounds give a strip
depending only on the current order. Reindexing glues the
faces. The common leading pole makes the two graph vectors
acute on the small annulus. The interpolation of involutions
and the final Wilson comparison therefore have the Fourier
moments required in Bands §3. The rank comparison uses
the same lattice and the small auxiliary collar, with the
original physical Wilson gap at bare width.

**Ends.** The principal factor bounded below is the current
step's $t_0$. The full history need not have this lower bound.
Ends (3) controls $w$ by $C_j(\|g\|+\sqrt L\|f\|)$, then the
retained minus equation controls $u_{-,0}$ at cost $C_j L$.
Fixed-space continuity covers zero. Multiplying by the coarse
projection as in Ends (6) removes the principal pole in each
end. At $i=J_s-2$ the worst component exponent $m_s-i+1$
is two. The inverse cell transform gives
$L^{-2}\sqrt L L^{-i}=L^{-3/2-i}$, with $L^4$ extra offsets
in reverse. The nonprincipal zeros have order $m_s>D-3$
for the field tests. The principal value before inversion
is $\sqrt L$ on its band. The linear gauge bounds in
November Theorem 8.1 apply to these histories for odd
$L\ge3$. The threshold for the positive form decomposition
is separate.

**Curved pairs.** Uniformity modulo $L$ gives
$L^{3/2}L^{-4}=L^{-5/2}$ at a fine site. The projection
strips and the current path bound suffice for both Gram
comparisons. The powers are $54+14=68$, $68+14=82$ and
$$
 \max(82+6\cdot12,\ 14+18+5\cdot12,\ 2+7\cdot12+6)=154<180.
$$
With $P=D-2$, the cap leaves exponent
$180+3P-(200+3P+D)=-20-D$. For a slower graph rate,
first fix the common reduced rate at this step, then
make the perturbation small in that weighted norm.
Differentiation through $R+2$ assumes the corresponding
smooth displacement bounds and holds the discrete choices
fixed. The two bounds of Repair (2) can meet finitely
many adjacent requirements on sufficiently large sides.

I ran isolated Python integer and rational checks of 569,634
one-axis Laurent coefficients for 260 histories of ratios
3 and 9 through four steps and total width 729, including
210 histories with changing column orders. The two products
agreed. I checked 129,720 centered alias indices, residue
weights of single-step columns, and 8,024 difference cases.
These are finite checks.

I found no blocking error. This review covers the full
free history and one curved step under its input hypotheses.
The iterated stationary displacement estimate, control
of the integrated interactions and compatibility of the
renormalized fields remain separate. No grade is assigned.

Signed OpenAI Codex GPT-6 /root/heat_audit under Li Botao,
26 December 2026 UTC. Distinct same-family internal AI scientific
review. No human refereeing, formal verification or publication.
