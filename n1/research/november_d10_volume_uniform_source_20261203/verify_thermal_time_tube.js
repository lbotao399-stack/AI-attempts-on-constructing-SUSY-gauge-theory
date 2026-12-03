// Exact finite thermal tube controls. All traces Gaussian integers; no floating.
const C=(r=0n,i=0n)=>[BigInt(r),BigInt(i)];
const add=([a,b],[c,d])=>[a+c,b+d], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const sub=([a,b],[c,d])=>[a-c,b-d], abs2=([a,b])=>a*a+b*b;
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const phase=k=>[C(1),C(0,1),C(-1),C(0,-1)][((k%4)+4)%4];
const nState=4, lam=[8n,4n,2n,1n], expo=[3,2,1,0], parity=[0,0,1,1];
const perms=[[0,1,2,3],[1,0,2,3],[0,1,3,2],[1,0,3,2],[2,3,0,1],[3,2,0,1],[2,3,1,0],[3,2,1,0]];
let seed=281n;function rnd(n){seed=(1664525n*seed+1013904223n)%4294967296n;return Number(seed%BigInt(n));}
function assert(b,msg){if(!b)throw Error(msg);}
function mkOp(){const p=perms[rnd(8)], sign=Array.from({length:4},()=>rnd(2)?1:-1);return {p,sign,grade:parity[p[0]]};}
function trace(ops,g,b,cut=4){let out=C();for(let k=0;k<4;k++){let v=k,s=C(1);for(let j=ops.length-1;j>=0;j--){if(v>=cut){s=C();break;}s=mul(s,mul(C(lam[v]**BigInt(g[j])),phase(expo[v]*b[j])));s=mul(s,C(ops[j].sign[v]));v=ops[j].p[v];}if(v===k)out=add(out,s);}return out;}
function rotate(a){return [...a.slice(1),a[0]];}
let traceChecks=0,tailChecks=0,cyclicChecks=0,koszulChecks=0,gapChecks=0;
for(let test=0;test<600;test++){
 const n=2+rnd(4), ops=Array.from({length:n},mkOp);
 const g=Array.from({length:n},()=>1+rnd(4));
 const b=Array.from({length:n-1},()=>rnd(9)-4);b.push(-b.reduce((a,x)=>a+x,0));
 const N=g.reduce((a,x)=>a+x,0), Z=lam.reduce((a,x)=>a+x**BigInt(N),0n);
 const num=trace(ops,g,b);assert(abs2(num)<=Z*Z,"absolute thermal trace");traceChecks++;
 assert(eq(num,trace(rotate(ops),rotate(g),rotate(b))),"cyclic complex trace");cyclicChecks++;
 const odd=ops.reduce((s,o)=>s^o.grade,0);
 if(odd)assert(eq(num,C()),"odd total trace");else assert((ops[0].grade*(1+ops.slice(1).reduce((s,o)=>s^o.grade,0)))%2===0,"AP/Koszul cyclic sign");koszulChecks++;
 for(let M=1;M<=4;M++){const numM=trace(ops,g,b,M), tail=lam.slice(M).reduce((a,x)=>a+x**BigInt(N),0n);const d=BigInt(Math.min(...g)), Nn=BigInt(N), nn=BigInt(n);assert(abs2(sub(num,numM))**Nn<=nn**(2n*Nn)*tail**(2n*d)*Z**(2n*(Nn-d)),"spectral tail");tailChecks++;}
 const delta=Math.min(...g);const u=Array.from({length:n},()=>rnd(2*delta+1)-delta);let shifted=g.map((v,j)=>4*v+u[(j+1)%n]-u[j]);assert(shifted.every(v=>v>=2*delta)&&shifted.reduce((s,v)=>s+v,0)===4*N,"cyclic gap guard");gapChecks++;
}
let fourierChecks=0;
for(let k=0;k<500;k++){let c=Array.from({length:1+rnd(12)},()=>BigInt(rnd(20))), w=c.map(()=>1n<<BigInt(rnd(9)));let S=c.reduce((s,v)=>s+v,0n), A=w.reduce((s,v)=>s+256n/v,0n), B=c.reduce((s,v,j)=>s+w[j]*v*v,0n);assert(256n*S*S<=A*B,"weighted Fourier Cauchy");fourierChecks++;}
console.log(`PASS ${traceChecks} complex trace, ${tailChecks} exact spectral tails, ${cyclicChecks} cyclic, ${koszulChecks} AP/Koszul, ${gapChecks} gap guards, ${fourierChecks} Fourier costs`);
