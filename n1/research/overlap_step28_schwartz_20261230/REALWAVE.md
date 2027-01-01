# Real SU(2) paths for the finite periodic determinant

[Mixed derivative](BACKGROUND.md) · [Actual AP probes](WAVES.md) · [Finite part](MESHLIMIT.md)

Use the [same real site functions](ChargeLimit/GRProfile.lean) as
in the massless Majorana calculation, with the cut `opposite N`.
For any real profile \(f\), the background is
\[
 U_a(x)=\exp[-\tfrac i2\sigma_3\, t f(x)\delta_{ai}].
\]
[link_eq](ChargeLimit/GRProfile.lean) identifies it with
`Tree.lift (Screening.probe i f) t` at **every amplitude**.
[GRLinks](ChargeLimit/GRLinks.lean) samples the four stored links of
each \(a,b\) face at \(x,x+e_a,x+e_b,x\), including the positive-link
origins for the two inverse factors. The resulting \(W\) uses the
[polarized Wilson second variation](WILSONFACE.md). The charged gradient
uses this same \(U\). [GRReference](ChargeLimit/GRReference.lean)
forms the regulated matrices with the ordinary conjugate transpose
\(R^*\), and the real-valued energy
\[
 E_f(t)=\sum_c\left\{\tfrac12\log
 \left|\frac{\det Q_{c,f}(t)}{\det Q_{c,f}(0)}\right|
 -\log\left|\frac{\det G_{c,f}(t)}{\det G_{c,f}(0)}\right|\right\}.
\]
The [nonvanishing and twice differentiability](ChargeLimit/GRRegular.lean)
proof applies locally at zero for every nonzero mass and integer wave.

## The factor of eight

Let \(z=(x,y)\) be coefficients of the negative and positive waves.
The [two-complex-variable extension](ChargeLimit/GRKernel.lean)
uses \(R(\bar y,\bar x)^*\) and admits a
[smooth complex logarithm](ChargeLimit/GRGenerating.lean) locally at
zero by normalizing each determinant to one there. Its real part
agrees with the original response on the independent real plane.
The real-field slice is \(x=\bar y\). With \(v_c=(-1,-1)/4\)
and \(v_s=(-i,i)/4\), the paths \(tv_c,tv_s\) give exactly the two
real probes, including the factor of \(-1/2\) in the generator.
For the complex Hessian \(A\),
\[
 A(v_c,v_c)+A(v_s,v_s)=\tfrac14 A(e_1,e_2).
\]
[polarize](ChargeLimit/GRPolar.lean) proves this calculation using
symmetry of the second Fréchet derivative. Taking half the ordinary
second derivative on each real path yields
\[
 [t^2]E_{\cos}(t)+[t^2]E_{\sin}(t)=I_N(d)/8.
\]
This includes coincident transfers. [Reversal](ChargeLimit/GRSymmetry.lean)
leaves the cosine unchanged and reverses the sine, so \(I_N(-d)=I_N(d)\).
At \(d=0\) only the constant profile contributes.

## A joint observable

[response_eq](ChargeLimit/GRObservable.lean) and [joint_limit](ChargeLimit/GRJoint.lean)
give the [same-period finite expansion](MESHLIMIT.md) directly for
\[
 \frac{[t^2]\,(E_{\cos}+E_{\sin}-E_1)-\mathcal L_{ij}}{C_N},
\]
where the first harmonic and the massless AP terms use precisely the
same two real paths. The constant-profile subtraction is explicit.
This calculation concerns the one-loop reference with the specified
completion and the AP Pfaffian in conventional Wilson units.
