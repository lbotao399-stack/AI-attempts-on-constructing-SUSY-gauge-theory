# Local guarded owner reserve on the unchanged global first geometry

Original main 4bdfc2e66e84f2767eaf084ee90b821a5eedc810.
Same physical G/V0 (ddb953d), actual guarded owner bound
(86bfb569), whole Gamma flag packet unique (76e64234).

There is an important logical issue with a global nonzero
guard used inside a component: the full mandatory-times-frozen
global product can vanish because a different Gamma's profile
or likelihood is zero. This gives no right to assert that a
nonzero local component payload vanishes or to apply a
numerical-owner hypothesis only proved under global nonzero.
Example: two disconnected one-owner Gammas, compulsory local
profile values 1 and 0. Gamma 1's local product can be 1 while
the global product is 0. One cannot use the latter guard to
prove the former's energy reserve.

The remedy does not invent a local chart or a truncated seed
graph. Work on the original full geometry G throughout.
For a fixed actual first augmented component Gamma, define
O_Gamma to be exactly the set of global full owners whose
required B key is in the final complete Gamma, after original
complete projected read and own-window closure; these O form
a disjoint partition of the original full owners because each
B key occurs once. The corresponding actual seed count is
n_Gamma = sum_{o in O_Gamma} nativeOwnerCount(G.sites,G.r,o).
This equals the cardinality of all actual global seed labels
whose owner is in O_Gamma. No independent seed count or local
quotient of the original owner graph. Restricting the seed
vertex set to exactly this subset would retain all members of
each selected connected component and induce precisely those
components, but the direct construction below does not need
to instantiate a second graph or local chart. Keep actual
raw/copied fields, global selected masks, all affine rows,
global Used coordinates and original Gaussian law.

The original generated owner product P_o(z) has exactly the
whole actual original owner query product and its own frozen
rows. Its actual exact factorization, already proved in
actualGeneratedOwnerProductExact, is
  [(product frozen s_zeta^-1)
   (product paired physical det exp(detLog))
   (product original Pr)] (product raw H1 likelihood)
   (product actual selected energy exponentials).
No independent copies. Therefore
  P_Gamma(z)= product_{o in O_Gamma} P_o(z)
is exactly the local required B product, and if it is
nonzero, every owner product is nonzero, every literal
required Pr of those owners is nonzero, and every selected
raw H1 likelihood of those owners is nonzero. Those are
precisely the live premises needed for each actual local
all-array strong witness/Box proof. Ancillary caps are on
these same actual owner rows. No premise on owners outside
O_Gamma, including their raw tags and profile values.

The attached source defines actualFirstGammaMandatoryLive432
and derives original local Pr/H1 nonzero by zero-factor
contradiction, via actualGeneratedOwnerProductExact. The
actual first primitive numerical construction on each genuine
local owner (same Raw(z), masks and all rows) then supplies
  |P_o(z)| <= exp[-a n_o - b M_o],
a=Re(beta)c t^2/2, b=Re(beta)mu' t/2,
only on this local live event. Multiplying over O_Gamma
retains actual n_Gamma and sum M_o; the physical packet
coverage from 76e64234 gives packet_Gamma <= sum M_o on
that same owner set. Thus for 0<=lambda<=b,
  exp(lambda packet_Gamma) |P_Gamma(z)|
    <= exp(-a n_Gamma).
If the local live event fails, the local product is exactly
zero and this inequality still holds without any hNum/hMag
premise. This is the direct localized analogue of
actualFullMandatoryMagnitudeReserve, called
actualFirstGammaGuardedMandatoryMagnitudeReserve432 in the
attached source. Its hNum/hMag are proof-dependent and
required only for owners in O_Gamma, only on the local
live event. It keeps all actual positive original geometry
and the same genuine count and pressure constants.

The empty O_Gamma case has n_Gamma=0 and true product 1,
while packet_Gamma is 0 by genuine packet coverage; no
artificial seed penalty or arbitrary owner insertion.

Summing n_Gamma over actual components recovers the one
global seed cardinality exactly, and the disjoint packet
bound likewise avoids duplication of magnitude reserve.
This local theorem should replace reliance on the global
live theorem inside a single Gamma's actual integrated
coefficient. Integrating product of the other local role
factors must still use the actual one component Used
marginal with exact factorization and all-output norm;
this theorem does not assert independent global samples,
complete marked emitter, strict native elaboration, physical
mass gap or T05 score.
