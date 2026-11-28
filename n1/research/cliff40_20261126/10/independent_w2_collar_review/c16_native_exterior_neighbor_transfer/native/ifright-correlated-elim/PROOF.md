# Actual neighboring right odd elimination and surviving shared-p2 bridge

Integrate original right **unrestricted** q=(5,5,2,3) along with all seven true adjacent even spins. The only surviving actual inputs of these factors are x=(5,4,3,3) and z=(5,6,3,3), two different native marked source-cap odds, **not** averaged independently. Their original C1 connectors are (5,4,2,3) and (5,6,2,3), each with actual other six input sum 6e0, coefficient (+1,0). q has one actual + fixed primitive and five remaining one-variable C1 factors with backgrounds 3e0 (one) and 7e0 (four). Exact topology and zero phases are asserted in check.py.

For F(g)=∑g^j/(4^j j!(j+1)!) and H(k;x,q)=F(k²||6e0+x+q||²), the genuine effective message is
    T(k;x,z)=∫ Haar(dq) W(k,q0) H(k;x,q) H(k;z,q),
    W=exp(k q0) F(k²(10+6q0)) F(k²(50+14q0))^4.
Return jet (T,T_k,0,0) in unscaled native units. Both connector K terms and all true W thermal terms are in T_k. This cluster is source-free, but x and z still enter real marked terms in the rest of R. Its K must be multiplied by the remaining raw S in any larger raw M. Crucially, previous right-x cap supplier already integrates x with the original first connector at fixed q. To substitute this elimination, remove that original connector from the x integrand and retain the source-bearing x,z when applying T. Multiplying T with the old already x-integrated answer is invalid.

## Actual positive correlated response, not product replacement

Take both surviving caps at exact same-radial x±=(999999/1000001,0,0,±2000/1000001), each strictly inside genuine chord radius 1/250. Reversal symmetry of q directions gives T++=T-- and T+-=T-+. Moreover
    T++−T+- = (1/2)∫ Haar(dq) W [H(x+,q)−H(x−,q)]² > 0
because the original F is strictly increasing and the two projected arguments differ on positive measure. The two-argument native transfer is therefore nonseparable, even absent of all numerical information. Both directed actual degree24/48 radial-polynomial quadrature orders 145 and 151 overlap; exact outward physical controls:
- T++/T+- in [1.000000011450,1.000000011452];
- native cross ratio (T++ T--)/(T+- T-+) in [1.000000022901,1.000000022903];
- **thermal derivative of log cross ratio** at k=1 in [3.5254e-8,3.5321e-8].
A true orthogonal input with the same near-cap radial lies strictly between both equal-direction extremes in Z, K and the isolated x-boundary K. Thus the actual thermal kernel also conveys angular feedback. These observations are conditioned on those two surviving variables, not an assertion about their eventual law or the island union.

As in the verified left full-Haar solver, the finite angular moment is exact pair counting with spherical uniform cross pairs, and the radial degree is <=216 after including five unary even factors, both connectors and exponential. Both native 145/151 second-kind rules suffice. Charge explicitly the seven F and one exponential finite tails and all thermal duals. No angular truncation or ratio fit occurs.

## Distinct original left-right bridge that does not use interior collar odds

At fixed p1, there is a true shared separator path
    f=(6,3,8,4) — yL=(5,3,8,4) — p2=(5,3,8,3) — yR=(5,3,9,3) — r=(5,4,9,3).
Both yL and yR are genuine h6, one on each native half, all four path coefficients +1 phase0; f is in active 18 left and r is unrestricted right. No path vertex is among the six left or three right collar odds. To see that conditional Haar integration need not erase this bridge, hold the other p2-neighbor odds at their original +e0 control; remaining factor W is exp(3 k u) F3 F7² (verified native roster). Integrate p2 over its true full angular support and original genuine radial band [-4/5,-5/13], adjacently integrating both evens. The same strict positive-square argument for unrestricted endpoints f±,r± now applies on every interior u of that true band, because W>0 and both h6 orientation-dependent kernels are identical. Thus even in a legitimate native local conditional test, the p2 bridge is not a product and is not mediated by the collar variables. Conditioning on all genuine separators makes L/R topology separate; integrating p2 can couple them back independently of the small collar sources. The unconditioned whole graph may induce additional correlations and its signed response is not asserted.

Replay: cd the restored original C16 replay tree; bash ifright-correlated-elim/run.sh . No Git, evidence-only local CPU.
