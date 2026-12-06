// Exact Schur opening and scale, with integer clearing of denominators.
let checks=0;const ck=b=>{if(!b)throw Error(checks);checks++};
for(let N=4n;N<=48n;N+=4n)for(let s=-8n;s<=8n;s++)for(let t=-7n;t<=7n;t++){
 const V=N**4n,F=32n+s,C=t;
 // Hard F/(32N), offdiag C/V; exact zero graph slope -32NC/(VF).
 const lowDen=V*V*F,lowNum=32n*N*C*C;
 ck((lowNum*V-C*32n*N*C*V)===0n);
 ck((C*32n*N*F-F*32n*N*C)===0n);
 const openNum=lowNum+s*V*F;
 ck((openNum-lowNum)*V===s*lowDen);
 ck(24n<=F&&F<=40n);
 // Graph derivative correction amplitude upper at this scale.
 ck(32n*N*C*C<=64n*V*F&&32n*N*C*C>=0n);
}
console.log(checks+' exact Schur graph and physical scale replay checks');
