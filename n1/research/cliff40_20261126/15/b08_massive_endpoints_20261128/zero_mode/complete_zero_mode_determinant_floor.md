# A finite-period massive floor from the complete spatial-zero current

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/acceptance_audit`. 27 November 2026, America/Los_Angeles.
Original Wilson–Majorana route, Issue 149, task `cliff40-15`, PR 166.
Exact input: `47c86c54fef029f2fd68d024d02c39a605bd7459`.

This is an authored bounded theorem, not this author's independent acceptance
review. It gives an explicit lower bound for the complete ordered reference
determinant. It does not give a positive-coupling physical determinant estimate,
an interacting mass solution, or additional milestone credit.

## 1. Exact input and statement

The input is the [complete all-period reference calculation](sources/all_period.md),
equations (3)–(23), at the immutable [source path](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/47c86c54fef029f2fd68d024d02c39a605bd7459/n1/research/cliff40_20261126/15/b08_interacting/tuning/sources/all_period.md).
Its Git blob is `c239929abce5b30522320ee2889c30b3a3b1fab8`.
[The source registry](source_registry.json) records the byte-exact local copy.

Keep the original full clover probe, both original spinor readouts, currents
`S_0` and `T_0`, all spinor and adjoint-color entries, every spatial momentum,
both thermal images, and the compact harmonic curvature. The reference is
precisely the fixed-period limit of each original current amplitude divided
by `g^2` as `g` decreases to zero. No limit uniform in period or physical
positive coupling is asserted.

For

\[
3\mid N,\qquad N\ge9,\qquad t=N/3,\qquad
0<|m|\le1/2592,
\]

use the existing zero-mode energy
`omega_f=|log(1+m)|`. Then the complete original reference determinant obeys

\[
\boxed{
\delta_{N,0}(m)\ge
\frac{72\sinh\omega_f\,\sinh(N\omega_f/3)}
{N^8(1+m)^2\cosh^2(N\omega_f/2)}>0.
}
\tag{1}
\]

Equivalently, with the full thermal images displayed,

\[
\boxed{
\delta_{N,0}(m)\ge
\frac{144\sinh\omega_f}{N^8(1+m)^2}
e^{-2N\omega_f/3}
\frac{1-e^{-2N\omega_f/3}}{(1+e^{-N\omega_f})^2}.
}
\tag{2}
\]

The spatial-zero mode here is the complete mode of the input, equation (12):
its electric clover covariance is `-2/N` and its magnetic covariance is
`1/N`. It combines the nonconstant electric covariance `-3/N` with the
compact harmonic covariance `1/N` on each plane. The theorem does not
isolate or substitute the harmonic curvature by itself.

## 2. A fully nonnegative remainder in the original determinant

Use exactly the input's scalar summation notation `p,E,B,a,r,x,y,z`, with
`h=N/2-t=N/6` and its centered difference `D` in the `h` variable. The physical
centered time difference is `-D`. At every momentum, including the complete
spatial-zero mode,

\[
p>0,\quad E\ge B\ge0,\quad |a|\le1,\quad r\ge0,
\quad x,y,z,Dx,Dy,Dz\ge0.
\tag{3}
\]

The original determinant is input equation (22). Expanding its two products
without deleting any term gives the exact identity

\[
\begin{aligned}
\delta_{N,0}
={}&\sum_{i,j}p_i p_jE_iE_j
       (x_iDx_j-z_iDz_j)\\
&+\sum_{i,j}p_i p_j\Big[
 B_iE_jx_iDx_j
 +(E_i+B_i)B_jr_jx_iDy_j\\
&\hspace{28mm}+2B_ir_iE_jy_iDx_j
 +2B_ir_iB_jr_jy_iDy_j\\
&\hspace{28mm}+E_j\{E_i-(E_i-B_i)a_i a_j\}z_iDz_j
\Big].
\end{aligned}
\tag{4}
\]

The indices `i,j` label the two independent complete momentum sums already
present in the original determinant; they are not field or source indices.
The first line is

\[
\frac12\sum_{i,j}p_iE_i p_jE_j
(x_iDx_j+x_jDx_i-z_iDz_j-z_jDz_i)\ge0
\tag{5}
\]

by the complete two-image inequality proved in input equations (16)–(20).
Its hypothesis `h>=1` holds here. Each summand inside the remaining square
bracket is nonnegative. For the only coefficient that contains a signed
factor, the exact inequality is

\[
E_i-(E_i-B_i)a_i a_j\ge E_i-(E_i-B_i)=B_i\ge0.
\tag{6}
\]

Thus a lower bound may retain the full spatial-zero contribution to the
nonnegative remainder in (4). Every other momentum, both independent sums,
and every electric–magnetic term remain in the equality (4).

## 3. Exact contribution of the complete spatial-zero mode

For `i=j=0`, input equation (12) gives

\[
E_0=2,\quad B_0=1,\quad r_0=0,\quad a_0^2=1,\qquad
p_0=\frac{6}{N^4(1+m)\cosh(N\omega_f/2)}.
\tag{7}
\]

Here `B_0` in (7) is the existing scalar clover-strength entry with momentum
label zero, not the physical cubic defect named `B_0` in the Ward identity.
The two quantities have different roles already explained in the input's
definition of the scalar clover strengths. No cubic defect is changed.

The two nonvanishing retained terms in (4) are exactly

\[
p_0^2(2x_0Dx_0+2z_0Dz_0).
\tag{8}
\]

At zero spatial momentum the exact two-image functions and centered
differences are

\[
\begin{aligned}
x_0&=\cosh(N\omega_f/6),&
Dx_0&=\sinh\omega_f\,\sinh(N\omega_f/6),\\
z_0&=\sinh(N\omega_f/6),&
Dz_0&=\sinh\omega_f\,\cosh(N\omega_f/6).
\end{aligned}
\tag{9}
\]

Substitution of (7)–(9) in (8) gives

\[
\begin{aligned}
p_0^2(2x_0Dx_0+2z_0Dz_0)
&=4p_0^2\sinh\omega_f
        \cosh(N\omega_f/6)\sinh(N\omega_f/6)\\
&=\frac{72\sinh\omega_f\,\sinh(N\omega_f/3)}
       {N^8(1+m)^2\cosh^2(N\omega_f/2)}.
\end{aligned}
\tag{10}
\]

Equations (4)–(6) prove (1). Multiplying out the exponentials in the exact
hyperbolic functions proves (2). The sign of `m` does not change this
calculation because both spatial-zero signed factors occur together as
`a_0^2=1`. At `m=0` the displayed lower bound is zero; the established
nonzero-momentum argument in the input still proves strict positivity there.

An independent check starts directly from the input's complete zero-mode
source table. Its entries are

\[
\begin{aligned}
c_{1,0}^{\text{zero}}&=-12\,\mathrm{scalar}/N^4,&
c_{2,0}^{\text{zero}}&=36U/N^4,\\
T_{1,0}^{\text{zero}}&=24U/N^4,&
T_{2,0}^{\text{zero}}&=-24\,\mathrm{scalar}/N^4.
\end{aligned}
\]

The names `U` and `scalar` are the two exact functions in input equation (13).
They retain both powers `(1+m)^(N-t-1)` and `(1+m)^(t-1)`. Their centered
differences are exactly

\[
\partial_0^c U=-\sinh(\log(1+m))\,\mathrm{scalar},\qquad
\partial_0^c\mathrm{scalar}=-\sinh(\log(1+m))\,U.
\]

The determinant of these four entries is

\[
\frac{576}{N^8}\sinh(\log(1+m))\,U\,\mathrm{scalar},
\]

which equals (10) for each sign of the mass. This check does not by itself
bound the full determinant; that implication is precisely the nonnegative
remainder argument (4)–(6).

## 4. A usable massive scale and acceptance boundary

For every fixed nonzero mass in the cap, the right-hand side of (2), after
multiplication by `(1+m)^2 N^8 exp(2N omega_f/3)`, tends to

\[
144\sinh\omega_f>0.
\tag{11}
\]

There is also a simple explicit finite bound. If `N omega_f>=3`, then
`exp(-2N omega_f/3)<1/4` and `exp(-N omega_f)<1/8`, because `exp(1)>2`.
Consequently the final image ratio in (2) is greater than `16/27`, and

\[
\boxed{
\delta_{N,0}(m)>
\frac{256\sinh\omega_f}{3N^8(1+m)^2}e^{-2N\omega_f/3}.
}
\tag{12}
\]

The exact complete formula (2) retains every thermal image; (12) is a
proved numerical lower bound on those images. Neither formula removes
spatial modes or changes the reference model. This improves the old
`exp(-N omega_f)/N^9` reference floor in the fixed nonzero mass regime.

The result is suitable for a relative estimate at a massive endpoint.
Transferring it to the actual law at `g_N^2=K_0/log N` still requires a
complete positive-coupling comparison at the displayed signal scale.
An endpoint theorem for this reference alone does not supply that comparison
or actual B08.3 witnesses. All original acceptance statements and scores
remain unchanged.

## 5. Verification scope

`python3 -I -B verify_complete_zero_mode_determinant_floor.py` checks the
complete two-index expansion, both signs of the original thermal zero-mode
current determinant, its exact exponential form, and the rational finite
constant in (12). It also verifies the immutable source bytes. These are
finite algebraic checks, not execution of the full physical integral or
formal verification of the imported analytic reference theorem.

The author must not independently accept this theorem's own scientific
claim; a distinct internal AI analytic review is required.
