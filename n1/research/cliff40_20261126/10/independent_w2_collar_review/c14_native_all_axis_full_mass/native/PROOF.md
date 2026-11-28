# Native full target-mass extension on the matched all-axis neighborhood

Original AP N6 beta8, target `h=1/41472`. Same physical p/r matched pair, true complete x, and true signed raw cofactor with common P_free(m) and original x-tilt normalization. First treat the actual frozen p/r/w and other exterior. At m=-h,-h/2,0,+h/2,+h, perform exactly the original 72 directed spatial x quadrature pairs and 144 rank-32 interval native solves per mass, using each mass's own exact free AP Fourier kernel and matching positive Pf branch. The common half-sum is signed before any thermal normalization. Complete x applies, not a restriction to its center or abelian angle.

For the continuum interpolation use the holomorphic numerator F(z) in the bare complex-mass disk |z|≤.2. At the true real frozen center m=0 a local Parseval/endpoint Woodbury bound yields original full-angle ||G(0)||<3; analytic Neumann continuation gives ||G(z)||<7.5 in this disk, and invertibility throughout. The free Green is similarly analytic. P(z)/P_free(z) has a unique holomorphic determinant square root there chosen from the original positive real phase and no zeros. The proof uses this only for analytic upper bounds, not to assert complex positivity. At the actual full x link use ||P_x G_free(z)P_x|| ≤ .297+|z|*.115/(1-2|z|), and genuine rank<=8 x perturbation with norm<=2. The actual remaining p/r/q spatial or temporal rank-8 factors have norm bounds .003601,.003601,.000001001, respectively. Bounding each log Pf factor by its rank gives |P(z)/P_free(z)|<10.01448. At the frozen source, C_F<50, S_F<.002; hence the complete physically normalized x-integral satisfies |F(z)|<17. Cauchy yields |F^(5)(t)|/5!≤17/(.2-h)^5 for all real |t|≤h. For u=t/h, |u(u²−1/4)(u²−1)|≤9/64. This proves an interpolation remainder <6.09325e−20 on the entire target, independent of assumptions about mass parity or derivatives fitted to endpoints.

Authentic full all-axis transport extends to the same total mass interval without new mass clipping: the original centered x Gauss-node source and tangent bounds certify g<3e−8 and P/P_free<1.02 throughout the target; complex continuation is not used for these real bounds. Prior local real G/endpoint caps tolerate the actual added h in the small residual budget .0073. Last 63 native full-angle axes use P_free(m) as their relative reference; norm of its mass-perturbed x endpoint ≤.297+h*.115/(1-2h) retains P/P_free<8. The directed all-angle real pads (true w tube, 835 quiet, 2989 clover and last 63) are individually replayed and total ≤5.830645e−18. Their radii are unchanged. The matching is still literal r inversion, q=w b e c^-1, with positive Haar-Jacobian and original signed denominator. No restriction to |m|≪h, but also no claim outside this matched geometric neighborhood.

Replay in the restored original C14 replay directory:
for k in am hm hp ap; do
  "$HOME/miniconda3/bin/python" -W error e07_kl_wide_x_directed_fourier_${k}.py
  "$HOME/miniconda3/bin/python" -W error e07_kl_wide_x_directed_cofactor_${k}.py
done
python3 -W error e07_kl_wide_x_mass_full_target_gate.py

Final checked result (all five nodes, four new real masses): certified upper
endpoints `-7.740927907155626e-18, -7.763651861806374e-18,
-7.786374009449024e-18, -7.809094349981884e-18, -7.831812883303296e-18`
(display numbers rounded), each width <2e−43. The exact rational
coefficient-plus-remainder gate gives frozen continuum upper
`<−7.67999549139114e−18`; after all native transport costs, raw
half-sum `<−1.84935049139114e−18` over the entire physical target
and the entire matched all-axis neighborhood. In original same-law
repaired ratio units the positive denominator is at most 9 common
unmarked units times W_mark, while H/W_mark>4900 on the original
w tube. Consequently the repaired matched ratio is strictly
`<−1.00686e−15` throughout the mass range. None of these inequalities
covers the complement of the matched neighborhood.
