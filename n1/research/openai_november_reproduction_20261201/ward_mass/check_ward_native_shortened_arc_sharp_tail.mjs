const q=(a,b=1n)=>[BigInt(a),BigInt(b)],add=([a,b],[c,d])=>q(a*d+b*c,b*d),neg=([a,b])=>q(-a,b),sub=(a,b)=>add(a,neg(b)),mul=([a,b],[c,d])=>q(a*c,b*d),div=([a,b],[c,d])=>q(a*d,b*c),eq=([a,b],[c,d])=>a*d===b*c;
const mat=(x,y)=>[q(x*x),q(x*y),q(y*y)], plus=(M,N)=>M.map((x,j)=>add(x,N[j])), minus=(M,N)=>M.map((x,j)=>sub(x,N[j])), sc=(a,M)=>M.map(x=>mul(a,x)), sum=(x)=>x.reduce(plus,mat(0n,0n)), same=(a,b)=>a.every((x,j)=>eq(x,b[j])), psd=([a,b,c])=>a[0]>=0n&&c[0]>=0n&&sub(mul(a,c),mul(b,b))[0]>=0n;
let seed=8101,n=0,noncomm=0;const rr=()=>BigInt((((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>10)%17)-8);
for(let j=0;j<4096;j++) {
 const z=q(1n+BigInt(j%7),8n);
 const xs=[q(0n),q(BigInt(j%7),8n),z,q(1n)];
 const ws=xs.map(()=>mat(rr(),rr()));
 const A=sum(ws), G=sum(ws.map((w,i)=>sc(xs[i],w))), H=sum(ws.slice(0,3).map((w,i)=>sc(xs[i],w)));
 const W1=minus(G,H),Wz=sc(div(q(1n),z),H),W0=minus(minus(A,W1),Wz);
 if(!psd(W1)||!psd(Wz)||!psd(W0))throw Error("tail cone");
 if(!same(sum([W0,Wz,W1]),A)||!same(plus(sc(z,Wz),W1),G)||!same(sc(z,Wz),H))throw Error("three-atom completion");
 const k=sub(add(mul(G[0],H[1]),mul(G[1],H[2])),add(mul(H[0],G[1]),mul(H[1],G[2])));
 if(k[0]!==0n) noncomm++;
 n+=6;
}
console.log(n+' exact compressed tail cone checks, '+noncomm+' noncommuting inputs');
