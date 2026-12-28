# Independent exact finite certificate replay and scope review

Node v24.24.0 replay of final `check_E16_first_nonminimum_scalar_N8N12_exact_projector_dec28.js` after prepending one line `const text=v=>console.log(JSON.stringify(v));` completed exit 0, stderr 0 bytes. Prefixed script SHA256 99aeaa08fbcd1da67e8d4c0c958ac4e852129375fd3cc0c086e8b744523336ff, output SHA256 ca474e1b81dca4468fba828d529bebe64b2c01fe65a1b46f289466ea40f28ccc. Independent Python trial through isqrt(1000003)=1000 confirmed primality. Output:

```
["basis",3,8,3,175,3,3,3]
["basis",4,8,8,325,8,23,4]
["r,j,dim,in,out,upper",4,8,8,3,4,1,"words",1703]
["basis",5,12,51,5700,51,577,11]
["basis",6,12,47,4856,47,592,7]
["r,j,dim,in,out,upper",6,12,47,26,21,0,"words",33214]
```

Reviewed against exact First.md §5 (blob 7e2782608c928f42c08c2967ecef9a8501b63f94), PR #1103 Character/README at 3b919e867dbf1de65e9f7151e56543223b0f7da8. Color raising coefficient −(u+1), lowering −(3−u) meet [E,F]=2u−2; divided derivative E/F give d−b+1,b+1, [E,F]=d−2b. Taylor convolution removes multinomial; increasing ordered odd pair matches half-bracket. FE on zero weight has l(l+1); integer projector with factors through exact spin upper bounds kills all non-singlets and is nonzero on singlets mod prime. Character subtraction gives exact rational invariant dimension; modular independent projected basis therefore certifies characteristic-zero rank lower bounds, rather than relying on lifting arbitrary modular kernels. Incoming+outgoing lower ranks and exact Jacobi square-zero yield stated cohomology upper. The N8 scalar product 4S20 S02−S11² is δ-closed, joint derivative scalar; on the common color axis the two indicated determinant pairs yield magnitude36, S11² cannot contribute. Holds for finite polynomial differential; physical zero additionally uses original First/Ring/Expansion/Curl separated assumptions, not a full physical differential identification. No grade, no external different-model approval.
